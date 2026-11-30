import Langlands.AbelianScheme.StrictDvrNeronTorsionPoints
import Langlands.AbelianScheme.RationalTorsionMonodromy
import Langlands.AbelianScheme.Tate.GeometricTorsionReduction
import Langlands.AlgebraicGeometry.EtaleGenericPullback
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction
import Langlands.GroupScheme.SmoothCommutativeTorsionEtale

/-! # Specialization of rational geometric torsion in a Néron model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.GroupScheme.Tate
open RationalTorsionMonodromy NeronModelInfra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem residue_precomp_injective_of_etale {S : Scheme.{u}} (X : Over S)
    [Etale X.hom] {R : Type u} [CommRing R] [IsLocalRing R]
    (s : Spec (.of R) ⟶ S) :
    Function.Injective (fun x : Over.mk s ⟶ X =>
      Spec.algebraMap R (ResidueField R) ≫ x.left) := by
  intro x y hxy
  apply Over.OverMorphism.ext
  let f := X.hom
  let r := Spec.algebraMap R (ResidueField R)
  let d := pullback.diagonal f
  have : IsOpenImmersion d := inferInstanceAs (IsOpenImmersion (pullback.diagonal X.hom))
  let q : Spec (.of R) ⟶ pullback f f :=
    pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm)
  have hfac : r ≫ q = (r ≫ x.left) ≫ d := by
    apply pullback.hom_ext
    · change (r ≫ q) ≫ pullback.fst f f = ((r ≫ x.left) ≫ d) ≫ pullback.fst f f
      simp only [Category.assoc, q, d, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · change (r ≫ q) ≫ pullback.snd f f = ((r ≫ x.left) ≫ d) ≫ pullback.snd f f
      simpa only [Category.assoc, q, d, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, r] using hxy.symm
  have hclosed : q (closedPoint R) ∈ d.opensRange := by
    let p : Spec (.of (ResidueField R)) := closedPoint (ResidueField R)
    have hr : r p = closedPoint R := PrimeSpectrum.comap_residue R _
    have hqp : q (r p) = d ((r ≫ x.left) p) := by
      calc
        q (r p) = (r ≫ q) p := (Scheme.Hom.comp_apply _ _ _).symm
        _ = ((r ≫ x.left) ≫ d) p := congrArg (fun a : Spec (.of (ResidueField R)) ⟶
            pullback f f => a p) hfac
        _ = d ((r ≫ x.left) p) := Scheme.Hom.comp_apply _ _ _
    rw [← hr, hqp, Scheme.Hom.mem_opensRange]
    exact Set.mem_range_self _
  have htop : q ⁻¹ᵁ d.opensRange = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem q hclosed
  have hq : Set.range q.base ⊆ Set.range d.base := by
    rintro _ ⟨p, rfl⟩
    rw [← Scheme.Hom.coe_opensRange]
    have hp : p ∈ q ⁻¹ᵁ d.opensRange := htop ▸ TopologicalSpace.Opens.mem_top p
    exact hp
  let l := IsOpenImmersion.lift d q hq
  have hl : l ≫ d = q := IsOpenImmersion.lift_fac _ _ _
  have hx := congrArg (fun h => h ≫ pullback.fst f f) hl
  have hy := congrArg (fun h => h ≫ pullback.snd f f) hl
  simp only [Category.assoc, d, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id, q, pullback.lift_fst, pullback.lift_snd] at hx hy
  exact hx.symm.trans hy

private theorem levelRestrict_surjective_of_rational {L : Type u} [Field L]
    (A : AbelianScheme (Spec (.of L))) (n : ℕ) (h : HasRationalGeometricTorsion A n) :
    Function.Surjective (levelRestrict A.toGrp
      (Over.homMk (Spec.algebraMap L (AlgebraicClosure L)) :
        Over.mk (Spec.algebraMap L (AlgebraicClosure L)) ⟶ Over.mk (𝟙 _)) n) := by
  intro x
  let a : Over.mk (Spec.algebraMap L (AlgebraicClosure L)) ⟶ Over.mk (𝟙 _) := Over.homMk _
  have hx : (Additive.toMul x).val ^ n = 1 :=
    (mem_levelGroup A.toGrp _ n _).mp (Additive.toMul x).property
  have hx' : (Additive.toMul x).val ∈ GroupScheme.torsionPoints A.toGrp (n : ℤ) _ :=
    (GroupScheme.mem_torsionPoints A.toGrp (n : ℤ) _ _).mpr (by simpa only [zpow_natCast] using hx)
  obtain ⟨y, hy⟩ := h (Additive.toMul x).val hx'
  have : Epi a.left := epi_specAlgebraMap L (AlgebraicClosure L)
  have : Epi a := Over.epi_of_epi_left a
  have hyPow : y ^ n = 1 := by
    apply (cancel_epi a).mp
    rw [MonObj.comp_pow, show a ≫ y = (Additive.toMul x).val from hy, hx, MonObj.comp_one]
  refine ⟨⟨y, (mem_levelGroup A.toGrp _ n y).mpr hyPow⟩, ?_⟩
  apply toSection_injective A.toGrp _ n
  exact hy

section Integral

variable {V W K L : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Algebra V W]
  [IsLocalHom (algebraMap V W)] [Algebra.IsSeparable (ResidueField V) (ResidueField W)]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field L] [Algebra V L] [Algebra W L] [IsFractionRing W L] [Algebra K L]
  [IsScalarTower V K L] [IsScalarTower V W L]

variable {B : AbelianScheme (Spec (.of K))} (N : NeronModel V K B)

/-- A rational generic level injects into the integral level via the extension
of its points over a uniformizer-preserving trait. -/
private theorem nonempty_integralLevel_embedding
    (hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W)
    (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : V)) :
    Nonempty (Level B.toGrp (Over.mk (Spec.algebraMap K L)) n ↪
      Level N.group.toGrp (Over.mk (Spec.algebraMap V W)) n) := by
  let b := specGenericFibreInclusion V K
  let F := Over.mk (Spec.algebraMap K L)
  let U := Over.mk (Spec.algebraMap V W)
  let a : (Over.map b).obj F ⟶ U := Over.homMk (Spec.algebraMap W L) (by
    change Spec.algebraMap W L ≫ Spec.algebraMap V W = Spec.algebraMap K L ≫ b
    simp only [b, specGenericFibreInclusion_eq, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext v
    exact (IsScalarTower.algebraMap_apply V W L v).symm.trans
      (IsScalarTower.algebraMap_apply V K L v))
  let eG : B.toGrp ≅ (Over.pullback b).mapGrp.obj N.group.toGrp :=
    CommGroupScheme.groupIso N.genericIso
  let e : (F ⟶ B.X) ≃* ((Over.map b).obj F ⟶ N.group.X) :=
    (((yonedaGrp.mapIso eG).app (.op F)).groupIsoToMulEquiv).trans
      (GroupScheme.baseChangePointsEquiv b N.group.toGrp F)
  let T := GroupScheme.torsion B.toGrp (n : ℤ)
  let inc : T.X ⟶ B.X := (GroupScheme.torsionι B.toGrp (n : ℤ)).hom.hom
  let j := (inc ≫ eG.hom.hom.hom).left ≫ pullback.fst N.group.X.hom b
  have hj : j ≫ N.group.X.hom = T.X.hom ≫ b := by
    have he := Over.w (inc ≫ eG.hom.hom.hom)
    change (inc ≫ eG.hom.hom.hom).left ≫ pullback.snd N.group.X.hom b = T.X.hom at he
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have huK : IsUnit (n : K) := by simpa using hu.map (algebraMap V K)
  have huK' : IsUnit (n : Γ(Spec (.of K), ⊤)) := by
    simpa using huK.map (Scheme.ΓSpecIso (.of K)).inv.hom
  obtain ⟨hfin, het⟩ := torsionFiniteEtale (Spec (.of K)) B n hn huK'
  let : IsFinite T.X.hom := hfin
  let : Etale T.X.hom := het
  let : IsSeparated N.group.X.hom := N.property.separated
  let : IsDominant (Spec.algebraMap W L) :=
    Langlands.AlgebraicGeometry.isDominant_fractionFieldMap W L
  let : IsReduced U.left := inferInstanceAs (IsReduced (Spec (.of W)))
  have hsep : Function.Injective (fun y : U ⟶ N.group.X => a ≫ y) := by
    intro y z h
    apply Over.OverMorphism.ext
    exact ext_of_isDominant_of_isSeparated N.group.X.hom
      ((Over.w y).trans (Over.w z).symm) (Spec.algebraMap W L)
      (congrArg CommaMorphism.left h)
  have hexists (x : Level B.toGrp F n) :
      ∃ y : Level N.group.toGrp U n, a ≫ (Additive.toMul y).val = e (Additive.toMul x).val := by
    let x₀ := (Additive.toMul x).val
    have hx : x₀ ^ n = 1 := (mem_levelGroup B.toGrp F n _).mp (Additive.toMul x).property
    obtain ⟨xT, hxT, -⟩ := (GroupScheme.existsUnique_torsion_lift_iff B.toGrp (n : ℤ) F x₀).mpr
      (by simpa only [zpow_natCast] using hx)
    obtain ⟨y, hy⟩ := exists_extend_neron_point_of_finiteEtale hmax N.group.X.hom N.property.neronMapping
      T.X.hom j hj xT.left (Over.w xT)
    let y₀ : U ⟶ N.group.X := Over.homMk y.1 y.2
    have hh : a ≫ y₀ = e x₀ := by
      apply Over.OverMorphism.ext
      change Spec.algebraMap W L ≫ y.1 = (e x₀).left
      rw [hy]
      change xT.left ≫ (inc ≫ eG.hom.hom.hom).left ≫ pullback.fst N.group.X.hom b =
        (x₀ ≫ eG.hom.hom.hom).left ≫ pullback.fst N.group.X.hom b
      simp only [Over.comp_left, Category.assoc]
      rw [← Category.assoc xT.left inc.left, ← Over.comp_left, hxT]
    have hyPow : y₀ ^ n = 1 := by
      apply hsep
      change a ≫ (y₀ ^ n) = a ≫ 1
      rw [MonObj.comp_pow, hh, ← map_pow, hx, map_one, MonObj.comp_one]
    exact ⟨⟨y₀, (mem_levelGroup N.group.toGrp U n y₀).mpr hyPow⟩, hh⟩
  refine ⟨⟨fun x => (hexists x).choose, ?_⟩⟩
  intro x y h
  apply toSection_injective B.toGrp F n
  apply e.injective
  exact ((hexists x).choose_spec).symm.trans
    ((congrArg (fun z => a ≫ (Additive.toMul z).val) h).trans (hexists y).choose_spec)

/-- A geometric level that is rational over `L` injects into the corresponding
level of the geometric special fibre. -/
theorem nonempty_geometricTorsion_specialization
    (hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W)
    (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : V))
    (hrat : HasRationalGeometricTorsion ((baseChange (Spec.algebraMap K L)).obj B) n) :
    Nonempty (Level ((baseChange (Spec.algebraMap K L)).obj B).toGrp
        (Over.mk (Spec.algebraMap L (AlgebraicClosure L))) n ↪
      Level N.geometricSpecialFibre.toGrp (Over.mk (𝟙 _)) n) := by
  let A := (baseChange (Spec.algebraMap K L)).obj B
  let eR := Function.Embedding.ofSurjective _ (levelRestrict_surjective_of_rational A n hrat)
  let eB := (fibreTorsionLinearEquiv B.toGrp (Spec.algebraMap K L) n).toEquiv.toEmbedding
  obtain ⟨eN⟩ := nonempty_integralLevel_embedding (L := L) N hmax n hn hu
  let k := ResidueField V
  let kW := ResidueField W
  let Ω := AlgebraicClosure k
  let emb : kW →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra kW Ω := emb.toRingHom.toAlgebra
  let c := Spec.algebraMap kW Ω
  let r := Spec.algebraMap W kW
  let U := Over.mk (Spec.algebraMap V W)
  let s := geometricSpecialPoint V
  let v : Over.mk s ⟶ U := Over.homMk (c ≫ r) (by
    change (c ≫ r) ≫ Spec.algebraMap V W = s
    simp only [c, r, s, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext a
    change emb (residue W (algebraMap V W a)) = algebraMap k Ω (residue V a)
    rw [← ResidueField.algebraMap_residue, emb.commutes])
  let G := N.group.toGrp
  let T := GroupScheme.torsion G (n : ℤ)
  let eT := kernelLevelEquiv G U n
  let inc := (GroupScheme.torsionι G (n : ℤ)).hom.hom
  let : Smooth N.group.X.hom := N.property.smooth
  have huV : IsUnit (n : Γ(Spec (.of V), ⊤)) := by
    simpa using hu.map (Scheme.ΓSpecIso (.of V)).inv.hom
  let : Etale T.X.hom := GroupScheme.torsion_etale_of_smooth_commGroupScheme N.group n huV
  let : Epi c := epi_specAlgebraMap kW Ω
  let eS : Level G U n ↪ Level G (Over.mk s) n := ⟨levelRestrict G v n, by
    intro x y h
    apply eT.symm.injective
    have hx : ((eT.symm x).toMul ≫ inc) = (Additive.toMul x).val :=
      congrArg (fun z => (Additive.toMul z).val) (eT.apply_symm_apply x)
    have hy : ((eT.symm y).toMul ≫ inc) = (Additive.toMul y).val :=
      congrArg (fun z => (Additive.toMul z).val) (eT.apply_symm_apply y)
    have h' : v ≫ (eT.symm x).toMul = v ≫ (eT.symm y).toMul := by
      apply (cancel_mono inc).mp
      rw [Category.assoc, Category.assoc, hx, hy]
      exact congrArg (fun z => (Additive.toMul z).val) h
    have h'' := congrArg CommaMorphism.left h'
    change (c ≫ r) ≫ (eT.symm x).toMul.left = (c ≫ r) ≫ (eT.symm y).toMul.left at h''
    simp only [Category.assoc] at h''
    have hp := residue_precomp_injective_of_etale T.X (Spec.algebraMap V W) ((cancel_epi c).mp h'')
    exact hp⟩
  let eGeom := (fibreTorsionLinearEquiv G s n).symm.toEquiv.toEmbedding
  exact ⟨(((eR.trans eB).trans eN).trans eS).trans eGeom⟩

end Integral

end Langlands.AbelianScheme
