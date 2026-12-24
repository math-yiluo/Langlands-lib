import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.Stabilization.Geometric.MultipleHom
import Langlands.GroupScheme.NormalQuotientExistenceProof
import Langlands.GroupScheme.Reductive.CentralQuotientReductiveProof
import Langlands.GroupScheme.Reductive.CentralTorusQuotientReduction
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.CentralIsogeny.PerfectComposition
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.PerfectQuotientImage
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.SimplyConnected.UniversalPropertyProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Passing the simply connected cover through a central quotient -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme

variable {F : Type u} [Field F]
    {M N Q : GroupScheme (Spec (CommRingCat.of F))}

private theorem finite_central (hM : IsSemisimple M) {k : N ⟶ M}
    (hk : IsClosedSubgroup k) (hc : IsCentral k) : IsFinite N.X.hom := by
  obtain ⟨Z, z, hz, hZ⟩ := hM.hasFiniteCenter
  have hle := (isCentral_iff_range_le_center k).mp hc
  let t := hz.isRepresentedBy.factorHom k hle
  have ht : t ≫ z = k := hz.isRepresentedBy.factorHom_comp k hle
  let : IsClosedImmersion t.hom.hom.left := IsClosedSubgroup.of_comp hz.1 (by rw [ht]; exact hk)
  rw [← Over.w t.hom.hom]
  infer_instance

private theorem qc_of_affine (f : M ⟶ Q) [IsAffineHom M.X.hom] [IsAffineHom Q.X.hom] :
    QuasiCompact f.hom.hom.left := by
  have : QuasiCompact (f.hom.hom.left ≫ Q.X.hom) := by rw [Over.w]; infer_instance
  exact QuasiCompact.of_comp _ Q.X.hom

/-- The fppf image of the original derived subgroup in a quotient is the
    full derived subgroup of that quotient. -/
private theorem derived_image {D I : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ M} {q : M ⟶ Q} {p : D ⟶ I} {j : I ⟶ Q}
    [QuasiCompact q.hom.hom.left] [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    [QuasiCompact p.hom.hom.left] [Flat p.hom.hom.left] [Surjective p.hom.hom.left]
    (hd : IsDerivedSubgroup d) (hj : IsClosedSubgroup j) (h : p ≫ j = d ≫ q) :
    IsDerivedSubgroup j := by
  have hc := PerfectQuotientImage.containsCommutators_range_of_factor d q j p
    hd.containsCommutators hj h
  refine ⟨hj, le_antisymm ?_ (derivedSubgroup_le_range j hj hc)⟩
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  apply SubgroupFunctor.comp_mem
  rw [mem_derivedSubgroup]
  intro B b hb hcomm
  let := hb.mono_overHom
  apply SubgroupFunctor.mem_range_of_comp_mem_range b p.hom.hom
  rw [← Grp.comp_hom_hom, h, Grp.comp_hom_hom]
  apply derivedSubgroup_le_range b hb hcomm
  apply mem_derivedSubgroup_comp q
  rw [← hd.2]
  exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩

variable [CharZero F] {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {C : Component F} {z : Z.toGrp ⟶ C.G} {q : C.G ⟶ Q}

/-- A presentation of the derived subgroup downstairs using the original
    simply connected group and the original covering map upstairs. -/
theorem CentralQuotient.exists_cover (h : CentralQuotient z q) :
    ∃ (I : GroupScheme (Spec (CommRingCat.of F))) (p : C.der ⟶ I) (j : I ⟶ Q),
      IsDerivedSubgroup j ∧ p ≫ j = C.d ≫ q ∧ IsCentralIsogeny p ∧
        IsSimplyConnectedCover (C.π ≫ p) := by
  let hD := C.cover.isSemisimple.isConnectedReductive
  let := hD.isAffineHom
  let := hD.smooth
  let := h.target.isAffineHom
  let := h.target.smooth
  let := h.source.isAffineHom
  obtain ⟨I, p, j, _, ha, hj, hp, hf⟩ := affineHomImage F _ _ (C.d ≫ q)
  let := h.quotient.1
  let := h.quotient.2.1
  let := hf.1
  let := hf.2.1
  let := qc_of_affine q
  let := qc_of_affine p
  have hd := derived_image C.derived hj hp
  have hI := derivedSubgroupSemisimple F _ _ _ h.target hd
  have hc : IsCentral (kernelι (C.d ≫ q)) := by
    apply IsCentral.of_comp C.derived.1.mono_overHom
    intro T x
    apply (isCentral_iff_range_le_center _).mp h.central
    rw [← h.quotient.2.2.2, mem_range_kernelι_iff, Grp.comp_hom_hom, Category.assoc,
      Category.assoc, ← Grp.comp_hom_hom, ← Category.assoc]
    exact (mem_range_kernelι_iff (C.d ≫ q) _).mp ⟨x, rfl⟩
  have hk : IsClosedSubgroup (kernelι (C.d ≫ q)) := by
    change IsClosedImmersion _
    infer_instance
  let := finite_central C.cover.isSemisimple hk hc
  have hi := hf.isCentralIsogeny_of_finite_subgroup hk.mono_overHom hc
  have hsc := C.cover.isSimplyConnected
  have hπ := IsCentralIsogeny.comp_of_derivedSubgroup_eq_top
    (semisimplePerfect F _ hsc.isSemisimple) C.cover.isCentralIsogeny hi
  exact ⟨I, p, j, hd, hp, hi, hI, hsc, hπ,
    simplyConnectedCentralCoverUniversalProperty F _ _ _ hsc hI hπ⟩

/-- A component quotient with a compatible choice of derived subgroup. -/
structure ComponentQuotient (C : Component F) (z : Z.toGrp ⟶ C.G) where
  group : GroupScheme (Spec (CommRingCat.of F))
  map : C.G ⟶ group
  central : CentralQuotient z map
  der : GroupScheme (Spec (CommRingCat.of F))
  derivedMap : C.der ⟶ der
  d : der ⟶ group
  derived : IsDerivedSubgroup d
  square : derivedMap ≫ d = C.d ≫ map
  isogeny : IsCentralIsogeny derivedMap
  cover : IsSimplyConnectedCover (C.π ≫ derivedMap)

namespace ComponentQuotient

/-- Equip a supplied central quotient with the derived image and cover. -/
def ofMap (h : CentralQuotient z q) : ComponentQuotient C z := by
  let a := CentralQuotient.exists_cover (C := C) h
  let b := a.choose_spec
  let c := b.choose_spec
  exact ⟨Q, q, h, a.choose, b.choose, c.choose, c.choose_spec.1,
    c.choose_spec.2.1, c.choose_spec.2.2.1, c.choose_spec.2.2.2⟩

/-- Choose the affine quotient by a central induced torus. -/
def ofEmbedding (hi : IsInducedTorus Z) (hz : IsClosedSubgroup z) (hc : IsCentral z) :
    ComponentQuotient C z := by
  let := C.reductive.smooth
  have hle := (isCentral_iff_range_le_center _).mp hc
  let a := normalSubgroupQuotientData z C.reductive.isAffineHom inferInstance hz
    (SubgroupFunctor.isNormal_of_le_center hle)
  have hQ := centralQuotientReductive F _ _ _ _ C.reductive a.2.property.1
    a.2.property.2.1 hle a.2.property.2.2
  exact ofMap (q := a.2.val) ⟨hi, hz, hc, a.2.property.2.2, C.reductive, hQ⟩

variable (A : ComponentQuotient C z)

/-- Use the same simply connected group as in the source component. -/
def component : Component F :=
  ⟨A.group, A.central.target, A.der, A.d, A.derived, C.sc, C.π ≫ A.derivedMap, A.cover⟩

theorem lift : A.component.π ≫ A.component.d = C.π ≫ C.d ≫ A.map := by
  change (C.π ≫ A.derivedMap) ≫ A.d = _
  rw [Category.assoc, A.square]

theorem project {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ C.sc.X) :
    A.component.project x = C.project x ≫ A.map.hom.hom := by
  unfold Component.project
  rw [A.lift, ← Category.assoc C.π, Grp.comp_hom_hom, Category.assoc]

end ComponentQuotient

/-- Quotient by the common torus on any component of a multiple group. -/
def quotientAt {H : MultipleGroup F} (W : CentralTorus H) (i : H.Index) :
    ComponentQuotient (H.component i) (W.embed i) :=
  ComponentQuotient.ofEmbedding W.induced (W.closed i) (W.central i)

end Langlands.Stabilization.Geometric.Descent
