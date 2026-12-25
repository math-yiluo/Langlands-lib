import Langlands.GroupScheme.Derived.PerfectQuotientImage
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.CentralIntersectionProof
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCentralProduct
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Derived subgroups under quotients by central subgroups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {G Q D E : GroupScheme (Spec (CommRingCat.of k))}

namespace IsDerivedSubgroup

open PerfectQuotientImage

/-- Let `q : G ⟶ Q` be a flat surjective homomorphism of connected reductive groups. The map
it induces between supplied derived subgroups is flat and surjective. -/
theorem flat_surjective_map (hG : IsConnectedReductive G) (hQ : IsConnectedReductive Q)
    {d : D ⟶ G} {e : E ⟶ Q} (hd : IsDerivedSubgroup d) (he : IsDerivedSubgroup e)
    (q : G ⟶ Q) [Flat q.hom.hom.left] [Surjective q.hom.hom.left] :
    Flat (hd.map he q).hom.hom.left ∧ Surjective (hd.map he q).hom.hom.left := by
  obtain ⟨hDs, hDc, hDa⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine hG hd
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffineHom Q.X.hom := hQ.isAffineHom
  have : Smooth Q.X.hom := hQ.smooth
  have : QuasiCompact q.hom.hom.left := by
    have : QuasiCompact (q.hom.hom.left ≫ Q.X.hom) := by
      rw [Over.w q.hom.hom]
      infer_instance
    exact QuasiCompact.of_comp _ Q.X.hom
  obtain ⟨C, inc, fac, hinc, hfac, hflat, hsurj, hqc, -, -, -, -⟩ :=
    HomImage.exists_image (d ≫ q)
  have : Flat fac.hom.hom.left := hflat
  have : Surjective fac.hom.hom.left := hsurj
  have : QuasiCompact fac.hom.hom.left := hqc
  have : IsClosedImmersion inc.hom.hom.left := hinc
  have : IsClosedImmersion e.hom.hom.left := he.1
  -- The image contains the derived subgroup of `Q`.
  have hcomm := containsCommutators_range_of_factor d q inc fac hd.containsCommutators hinc hfac
  have hle₁ : SubgroupFunctor.range e ≤ SubgroupFunctor.range inc := by
    rw [he.2]
    exact derivedSubgroup_le_range inc hinc hcomm
  -- The image is contained in the derived subgroup of `Q`.
  have hsq : (hd.map he q).hom.hom.left ≫ e.hom.hom.left =
      fac.hom.hom.left ≫ inc.hom.hom.left := by
    rw [← Over.comp_left, ← Over.comp_left, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      hd.map_comp he q, hfac]
  obtain ⟨l, hl⟩ := exists_lift_of_effectiveEpi _ _ _ _ hsq
  have hlw : l ≫ E.X.hom = C.X.hom := by
    rw [← Over.w e.hom.hom, ← Category.assoc, hl, Over.w]
  let lO : C.X ⟶ E.X := Over.homMk l hlw
  have hlO : lO ≫ e.hom.hom = inc.hom.hom := Over.OverMorphism.ext hl
  have hle₂ : SubgroupFunctor.range inc ≤ SubgroupFunctor.range e := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr ⟨y ≫ lO, by rw [Category.assoc, hlO]⟩
  have hrange : SubgroupFunctor.range inc = SubgroupFunctor.range e := le_antisymm hle₂ hle₁
  have hrep : (SubgroupFunctor.range e).IsRepresentedBy inc :=
    ⟨Over.mono_of_mono_left _, hrange⟩
  have hrepe : (SubgroupFunctor.range e).IsRepresentedBy e := ⟨Over.mono_of_mono_left _, rfl⟩
  let φ : C ≅ E := hrep.isoOfIsRepresentedBy hrepe
  have hφ : φ.hom ≫ e = inc := hrep.isoOfIsRepresentedBy_hom_comp hrepe
  have hmap : hd.map he q = fac ≫ φ.hom := by
    apply hrepe.hom_ext
    rw [hd.map_comp he q, Category.assoc, hφ, hfac]
  have hiso : IsIso φ.hom.hom.hom.left :=
    (Over.forget _).map_isIso ((Grp.forget _).mapIso φ).hom
  rw [hmap, Grp.comp_hom_hom, Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

/-- Let `q : G ⟶ Q` be a homomorphism of connected reductive groups whose kernel is central.
The map it induces between supplied derived subgroups has finite kernel. -/
theorem isFinite_kernel_map_of_central_kernel_points (hG : IsConnectedReductive G) (hQ : IsConnectedReductive Q)
    {d : D ⟶ G} {e : E ⟶ Q} (hd : IsDerivedSubgroup d) (he : IsDerivedSubgroup e)
    (q : G ⟶ Q)
    (hcent : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X),
      x ≫ q.hom.hom = 1 → x ∈ (center G).carrier T) :
    IsFinite (kernel (hd.map he q)).X.hom := by
  obtain ⟨-, -, hDa⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine hG hd
  obtain ⟨-, -, hEa⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine hQ he
  obtain ⟨Cc, c, hc, hcrange, hcfin⟩ := derivedCentralIntersectionFiniteness k G D d hG hd
  have : IsClosedImmersion c.hom.hom.left := hc
  have : IsFinite Cc.X.hom := hcfin
  let f := hd.map he q
  have hle : SubgroupFunctor.range (kernelι f) ≤ SubgroupFunctor.range c := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hcrange, SubgroupFunctor.mem_comap]
    apply hcent
    have hy : (y ≫ (kernelι f).hom.hom) ≫ f.hom.hom = 1 := (kernelPointsEquiv f T y).2
    calc ((y ≫ (kernelι f).hom.hom) ≫ d.hom.hom) ≫ q.hom.hom
        = ((y ≫ (kernelι f).hom.hom) ≫ f.hom.hom) ≫ e.hom.hom := by
          rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← hd.map_comp he q,
            Grp.comp_hom_hom, Category.assoc]
          simp only [Category.assoc]; rfl
      _ = 1 := by rw [hy, MonObj.one_comp]
  have hcrep : (SubgroupFunctor.range c).IsRepresentedBy c := ⟨Over.mono_of_mono_left _, rfl⟩
  let t := hcrep.factorHom (kernelι f) hle
  have ht : t ≫ c = kernelι f := hcrep.factorHom_comp (kernelι f) hle
  have : IsSeparated E.X.hom := inferInstance
  have hkc : IsClosedImmersion (t.hom.hom.left ≫ c.hom.hom.left) := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, ht]
    infer_instance
  have : IsClosedImmersion t.hom.hom.left := IsClosedImmersion.of_comp _ c.hom.hom.left
  rw [← Over.w t.hom.hom]
  infer_instance

/-- **Derived subgroups of a central quotient.** Let `q : G ⟶ Q` be a flat surjective
homomorphism of connected reductive groups over a field whose kernel consists of central
points. Then the derived subgroups of `G` and `Q` have Lie algebras of the same dimension. -/
theorem lieDimension_eq_of_central_quotient (hG : IsConnectedReductive G)
    (hQ : IsConnectedReductive Q) {d : D ⟶ G} {e : E ⟶ Q} (hd : IsDerivedSubgroup d)
    (he : IsDerivedSubgroup e) [IsAffineHom D.X.hom] [IsAffineHom E.X.hom]
    (q : G ⟶ Q) [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    (hcent : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X),
      x ≫ q.hom.hom = 1 → x ∈ (center G).carrier T) :
    Lie.dimension D = Lie.dimension E := by
  obtain ⟨hDs, -, -⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine hG hd
  obtain ⟨hEs, -, -⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine hQ he
  let f := hd.map he q
  obtain ⟨hflat, -⟩ := flat_surjective_map hG hQ hd he q
  have : Flat f.hom.hom.left := hflat
  have : IsFinite (kernel f).X.hom := isFinite_kernel_map_of_central_kernel_points hG hQ hd he q hcent
  have : LocallyOfFiniteType f.hom.hom.left := by
    have : LocallyOfFiniteType (f.hom.hom.left ≫ E.X.hom) := by
      rw [Over.w f.hom.hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ E.X.hom
  have : LocallyQuasiFinite f.hom.hom.left := HomIsogeny.locallyQuasiFinite_of_finite_kernel f
  exact Lie.finrank_kernel_eq_of_flat_locallyQuasiFinite f

end IsDerivedSubgroup

/-- The kernel of an fppf quotient by a central subgroup consists of central points. -/
theorem RelativeRoot.IsFppfQuotient.mem_center_of_comp_eq_one {Z : GroupScheme (Spec (CommRingCat.of k))}
    {z : Z ⟶ G} (hz : IsCentral z) {q : G ⟶ Q}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range z) q)
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X) (hx : x ≫ q.hom.hom = 1) :
    x ∈ (center G).carrier T := by
  have hmem : x ∈ (SubgroupFunctor.range (kernelι q)).carrier T :=
    SubgroupFunctor.mem_range.mpr
      ⟨(kernelPointsEquiv q T).symm ⟨x, hx⟩,
        by rw [← kernelPointsEquiv_val, MulEquiv.apply_symm_apply]⟩
  rw [hq.2.2.2] at hmem
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hmem
  exact hz T y

end Langlands.GroupScheme
