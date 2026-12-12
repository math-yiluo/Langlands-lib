import Langlands.BaseChange.Unitary.SimilitudeStableRegularity
import Langlands.AlgebraicGeometry.FieldExtensionAffineDescentProof
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Reductive.RootKernelCenter

/-! # Descent of conjugation on toral centralizers -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

universe u

section Centralizers

variable {S : Scheme.{u}} {G T T' : GroupScheme S} {j : T ⟶ G} {j' : T' ⟶ G}
  {x y : 𝟙_ (Over S) ⟶ G.X} {U : Over S}
  (hx : (G.pointCentralizer x).IsRepresentedBy j)
  (hy : (G.pointCentralizer y).IsRepresentedBy j')
  (c : U ⟶ G.X) (hc : c * (toUnit U ≫ x) * c⁻¹ = toUnit U ≫ y)

include hc in
private theorem restrict_conjugator {Z : Over S} (a : Z ⟶ U) :
    (a ≫ c) * (toUnit Z ≫ x) * (a ≫ c)⁻¹ = toUnit Z ≫ y := by
  have h := congrArg (fun z => a ≫ z) hc
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc, ← Category.assoc, toUnit_unique (a ≫ toUnit U) (toUnit Z)] at h
  exact h

private def conjugationOnCentralizers {Z : Over S} (a : Z ⟶ U) :
    (G.pointCentralizer x).carrier Z ≃* (G.pointCentralizer y).carrier Z := by
  let e := MulAut.conj (a ≫ c)
  have he : e (toUnit Z ≫ x) = toUnit Z ≫ y := restrict_conjugator c hc a
  refine
    { toFun := fun g => ⟨e g.val, ?_⟩
      invFun := fun g => ⟨e.symm g.val, ?_⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.val)
      right_inv := fun g => Subtype.ext (e.apply_symm_apply g.val)
      map_mul' := fun g h => Subtype.ext (map_mul e g.val h.val) }
  · rw [G.mem_pointCentralizer, ← he, ← map_mul, ← map_mul,
      (G.mem_pointCentralizer x g.val).mp g.property]
  · have hh : e.symm (toUnit Z ≫ y) = toUnit Z ≫ x := by
      rw [← he, MulEquiv.symm_apply_apply]
    rw [G.mem_pointCentralizer, ← hh, ← map_mul, ← map_mul,
      (G.mem_pointCentralizer y g.val).mp g.property]

private def centralizerLocalIso : LocalGroupIso T T' U where
  toFun a := ((hx.pointsEquiv _).trans (conjugationOnCentralizers c hc a)).trans
    (hy.pointsEquiv _).symm
  naturality {Z Z'} f a g := by
    apply hy.1.right_cancellation
    rw [Category.assoc]
    change (hy.pointsEquiv Z').symm
        (conjugationOnCentralizers c hc (f ≫ a) (hx.pointsEquiv Z' (f ≫ g))) ≫ j'.hom.hom =
      f ≫ ((hy.pointsEquiv Z).symm
        (conjugationOnCentralizers c hc a (hx.pointsEquiv Z g)) ≫ j'.hom.hom)
    rw [hy.pointsEquiv_symm_comp, hy.pointsEquiv_symm_comp]
    change ((f ≫ a) ≫ c) * ((f ≫ g) ≫ j.hom.hom) * ((f ≫ a) ≫ c)⁻¹ =
      f ≫ ((a ≫ c) * (g ≫ j.hom.hom) * (a ≫ c)⁻¹)
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Category.assoc]

private theorem centralizerLocalIso_comp {Z : Over S} (a : Z ⟶ U) (g : Z ⟶ T.X) :
    (centralizerLocalIso hx hy c hc).toFun a g ≫ j'.hom.hom =
      (a ≫ c) * (g ≫ j.hom.hom) * (a ≫ c)⁻¹ :=
  hy.pointsEquiv_symm_comp _

private theorem centralizerLocalIso_independent [IsCommMonObj T.X] :
    (centralizerLocalIso hx hy c hc).IsIndependent := by
  intro Z a b g
  change (centralizerLocalIso hx hy c hc).toFun a g =
    (centralizerLocalIso hx hy c hc).toFun b g
  apply hy.1.right_cancellation
  rw [centralizerLocalIso_comp, centralizerLocalIso_comp]
  let v := (b ≫ c)⁻¹ * (a ≫ c)
  let xZ := toUnit Z ≫ x
  have hv : v * xZ * v⁻¹ = xZ := by
    calc
      v * xZ * v⁻¹ = (b ≫ c)⁻¹ * ((a ≫ c) * xZ * (a ≫ c)⁻¹) * (b ≫ c) := by
        dsimp only [v]
        group
      _ = xZ := by
        change (b ≫ c)⁻¹ * ((a ≫ c) * (toUnit Z ≫ x) * (a ≫ c)⁻¹) * (b ≫ c) =
          toUnit Z ≫ x
        rw [restrict_conjugator c hc a, ← restrict_conjugator c hc b]
        group
  let h := (hx.pointsEquiv Z).symm
    ⟨v, (G.mem_pointCentralizer x v).mpr (mul_inv_eq_iff_eq_mul.mp hv)⟩
  have hh : h ≫ j.hom.hom = v := hx.pointsEquiv_symm_comp _
  have hcomm : Commute v (g ≫ j.hom.hom) := by
    rw [← hh]
    change (h ≫ j.hom.hom) * (g ≫ j.hom.hom) =
      (g ≫ j.hom.hom) * (h ≫ j.hom.hom)
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm h g]
  calc
    (a ≫ c) * (g ≫ j.hom.hom) * (a ≫ c)⁻¹ =
      (b ≫ c) * (v * (g ≫ j.hom.hom) * v⁻¹) * (b ≫ c)⁻¹ := by
        dsimp only [v]
        group
    _ = _ := by
      rw [hcomm.eq, mul_assoc (g ≫ j.hom.hom) v v⁻¹, mul_inv_cancel, mul_one]

include hx hy hc in
private theorem centralizerIso_exists [IsCommMonObj T.X]
    [QuasiCompact U.hom] [Flat U.hom] [Surjective U.hom] :
    ∃ e : T ≅ T', ∀ {A : GroupScheme S} (a : A ⟶ T),
      IsCentral (a ≫ j) → a ≫ e.hom ≫ j' = a ≫ j := by
  let e := centralizerLocalIso hx hy c hc
  have he : e.IsIndependent := centralizerLocalIso_independent hx hy c hc
  let E := e.descend he
  refine ⟨E, ?_⟩
  intro A a ha
  apply hom_ext_points
  intro Z p
  let π := fst Z U
  have : EffectiveEpi π.left := by
    change EffectiveEpi (Limits.pullback.fst Z.hom U.hom)
    infer_instance
  apply Over.OverMorphism.ext
  apply (cancel_epi π.left).mp
  have hd : (π ≫ (p ≫ a.hom.hom)) ≫ E.hom.hom.hom =
      e.toFun (snd Z U) (π ≫ (p ≫ a.hom.hom)) := by
    calc
      _ = π ≫ ((p ≫ a.hom.hom) ≫ (e.toLocalGroupHom.descend he).hom.hom) :=
        Category.assoc _ _ _
      _ = π ≫ e.toLocalGroupHom.value he (p ≫ a.hom.hom) :=
        congrArg (π ≫ ·) (e.toLocalGroupHom.comp_descend he Z _)
      _ = _ := e.toLocalGroupHom.comp_value he π (snd Z U) _
  have hZ : π ≫ (p ≫ (a ≫ E.hom ≫ j').hom.hom) =
      π ≫ (p ≫ (a ≫ j).hom.hom) := by
    simp only [Grp.comp_hom_hom, ← Category.assoc]
    rw [Category.assoc π p a.hom.hom, hd, centralizerLocalIso_comp hx hy c hc]
    have hcentral : (π ≫ (p ≫ a.hom.hom)) ≫ j.hom.hom ∈
        (center G).carrier (Z ⊗ U) := by
      simpa only [Grp.comp_hom_hom, Category.assoc] using ha (Z ⊗ U) (π ≫ p)
    have hh := commute_of_mem_center hcentral (snd Z U ≫ c)
    rw [hh.eq.symm]
    group
  exact congrArg (fun z => z.left) hZ

end Centralizers

section AffineTests

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem affinePointMap_eq_toUnit (x : G.affinePoints (CommAlgCat.of F F))
    (A : CommAlgCat (CommRingCat.of F)) :
    G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x =
      toUnit ((algSpec (CommRingCat.of F)).obj (op A)) ≫ (rationalCoeffEquiv F G).symm x := by
  let a : CommAlgCat.of F F ⟶ A := CommAlgCat.ofHom (Algebra.ofId F A)
  let i : ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F))) ⟶
      𝟙_ (Over (Spec (CommRingCat.of F))) := (ringTestSelfIso F).hom
  let x₀ := (rationalCoeffEquiv F G).symm x
  have hx : i ≫ x₀ = x :=
    (rationalCoeffEquiv F G).apply_symm_apply x
  change G.affinePointMap a x = toUnit _ ≫ x₀
  rw [GroupScheme.affinePointMap_apply, ← hx, ← Category.assoc]
  exact congrArg (· ≫ x₀) (toUnit_unique _ _)

private theorem affineCentralizer_membership (x : G.affinePoints (CommAlgCat.of F F))
    (A : CommAlgCat (CommRingCat.of F)) (p : G.affinePoints A) :
    p ∈ (G.pointCentralizer ((rationalCoeffEquiv F G).symm x)).carrier
        ((algSpec (CommRingCat.of F)).obj (op A)) ↔
      p ∈ twistedCentralizer (MonoidHom.id _)
        (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x) := by
  rw [G.mem_pointCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    affinePointMap_eq_toUnit]

private theorem regular_representsCentralizer
    (x : G.affinePoints (CommAlgCat.of F F))
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ G}
    (hj : IsSimilitudeCentralizerTorus x j) :
    (G.pointCentralizer ((rationalCoeffEquiv F G).symm x)).IsRepresentedBy j := by
  have : Mono j.hom.hom.left := hj.2.1.mono
  let : Mono j.hom.hom := Over.mono_of_mono_left _
  let : IsCommMonObj T.toGrp.X := hj.1.isCommMonObj
  refine ⟨inferInstance, G.range_eq_pointCentralizer _ ?_⟩
  apply SubgroupFunctor.le_range_of_all_spectrum_tests
  intro A f p hp
  let a := (Spec.preimage f).hom
  let : Algebra F A := a.toAlgebra
  let B := CommAlgCat.of F A
  let V := (algSpec (CommRingCat.of F)).obj (op B)
  let e : V ≅ Over.mk f := Over.isoMk (Iso.refl _) (by
    change 𝟙 (Spec A) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F A))
    rw [Category.id_comp, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage])
  have h := (G.pointCentralizer ((rationalCoeffEquiv F G).symm x)).comp_mem e.hom hp
  have he := (affineCentralizer_membership x B (e.hom ≫ p)).mp h
  rw [← hj.2.2 B] at he
  obtain ⟨z, hz⟩ := he
  change z ≫ j.hom.hom = e.hom ≫ p at hz
  exact SubgroupFunctor.mem_range.mpr
    ⟨e.inv ≫ z, by rw [Category.assoc, hz, Iso.inv_hom_id_assoc]⟩

end AffineTests

/-- Geometric conjugation transfers the toral centralizer and its scalar split component. -/
theorem similitudeStableRegularity : SimilitudeStableRegularity := by
  intro F _ G _ i elliptic x y hi hx hxy
  obtain ⟨T, j, hj, hjell⟩ := hx
  let x₀ := (rationalCoeffEquiv F G).symm x
  let y₀ := (rationalCoeffEquiv F G).symm y
  have hj₀ := regular_representsCentralizer x hj
  obtain ⟨C, q, hq, hqclosed⟩ := G.pointCentralizer_isClosedRepresentable y₀
  obtain ⟨c, _, hc⟩ := hxy
  let A := CommAlgCat.of F (AlgebraicClosure F)
  let U := (algSpec (CommRingCat.of F)).obj (op A)
  change c⁻¹ * G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) x * c =
    G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F A)) y at hc
  rw [affinePointMap_eq_toUnit, affinePointMap_eq_toUnit] at hc
  have hc' : c⁻¹ * (toUnit U ≫ x₀) * (c⁻¹)⁻¹ = toUnit U ≫ y₀ := by
    rw [inv_inv]
    exact hc
  have hU : Flat U.hom ∧ Surjective U.hom :=
    (flat_and_surjective_SpecMap_iff _).2
      Langlands.AlgebraicGeometry.FieldExtensionAffineDescent.faithfullyFlat_algebraMap
  have : Flat U.hom := hU.1
  have : Surjective U.hom := hU.2
  have : QuasiCompact U.hom := by
    change QuasiCompact (Spec.algebraMap F (AlgebraicClosure F))
    infer_instance
  let : IsCommMonObj T.toGrp.X := hj.1.isCommMonObj
  obtain ⟨e, he⟩ := centralizerIso_exists hj₀ hq c⁻¹ hc'
  refine ⟨T, e.hom ≫ q, ⟨hj.1, hqclosed.iso_comp e, ?_⟩, ?_⟩
  · intro B
    ext p
    rw [← affineCentralizer_membership]
    constructor
    · rintro ⟨z, hz⟩
      change z ≫ (e.hom ≫ q).hom.hom = p at hz
      exact hq.2 ▸ SubgroupFunctor.mem_range.mpr
        ⟨z ≫ e.hom.hom.hom, by simpa only [Grp.comp_hom_hom, Category.assoc] using hz⟩
    · intro hp
      let Z := (algSpec (CommRingCat.of F)).obj (op B)
      let z := (hq.pointsEquiv Z).symm ⟨p, hp⟩
      refine ⟨z ≫ e.inv.hom.hom, ?_⟩
      change (z ≫ e.inv.hom.hom) ≫ (e.hom.hom.hom ≫ q.hom.hom) = p
      rw [Category.assoc, ← Category.assoc e.inv.hom.hom, ← Grp.comp_hom_hom,
        e.inv_hom_id, Grp.id_hom_hom, Category.id_comp]
      exact hq.pointsEquiv_symm_comp _
  · intro h
    obtain ⟨a, ha, hasplit⟩ := hjell h
    exact ⟨a, (he a (ha ▸ hi)).trans ha, hasplit⟩

end Langlands.BaseChange.Unitary
