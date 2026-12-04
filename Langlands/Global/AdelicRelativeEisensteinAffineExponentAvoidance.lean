import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicEisensteinStandardizationReduction

/-! # Avoidance of the relative paired exponent zeros -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global

private theorem dense_ne_zero_affineMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X →ᵃ[ℝ] ℂ) (hne : ∃ x, f x ≠ 0) : Dense {x | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  by_cases hfx : f x = 0
  · obtain ⟨w, hw⟩ := hne
    let line := AffineMap.lineMap (k := ℝ) x w
    have hV : IsOpen (line ⁻¹' U) := hU.preimage line.continuous_of_finiteDimensional
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0
      (by simpa only [mem_preimage, line, AffineMap.lineMap_apply_zero] using hx)
    have ht : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      linarith
    have hfw : f.linear (w - x) = f w := by
      simpa only [vsub_eq_sub, hfx, sub_zero] using f.linear_apply_vsub w x
    refine ⟨line (r / 2), hball ht, ?_⟩
    change f (AffineMap.lineMap x w (r / 2)) ≠ 0
    rw [AffineMap.lineMap_apply_module', ← vadd_eq_add,
      f.map_vadd, vadd_eq_add, map_smul, hfw, hfx, add_zero]
    exact smul_ne_zero (by positivity) hw
  · exact ⟨x, hx, hfx⟩

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

private def ChamberCoweight (SQ : Finset Roots) (R : Idx) (α : Roots) :=
  {H : V T // (∀ β ∈ R.1, eval T β H = 0) ∧
    ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H = 0 ∧
    ∀ β ∈ SQ, β ∉ R.1 → eval T β H = if β = α then 1 else 0}

include hν in
omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem subsingleton_chamberCoweight {SQ : Finset Roots}
    (hSQ : (SQ : Set Roots) ⊆ simpleRelativeRoots i ν) (R : Idx) (α : Roots) :
    Subsingleton (ChamberCoweight hG hi D SQ R α) := by
  refine ⟨fun u v => Subtype.ext ?_⟩
  have hdiff : u.1 - v.1 ∈ rootAnnihilator T (SQ : Set Roots) := by
    apply (mem_rootAnnihilator _ _).mpr
    intro β hβ
    rw [map_sub]
    by_cases hβR : β ∈ R.1
    · rw [u.2.1 β hβR, v.2.1 β hβR, sub_self]
    · rw [u.2.2.2 β hβ hβR, v.2.2.2 β hβ hβR, sub_self]
  have hproj : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (u.1 - v.1) =
      u.1 - v.1 := by
    rw [← ArthurRelative.levelProjection_eq_projectionOnto hG hi hν D hSQ,
      Submodule.projectionOnto_apply_of_mem_left _ hdiff]
  rw [map_sub, u.2.2.1, v.2.2.1, sub_self] at hproj
  exact sub_eq_zero.mp hproj.symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private def pairedRelativeExponentAffine (SQ : Finset Roots) (R : Idx) (H : V T)
    (a a' : X →ᵃ[ℝ] ComplexCharacterParameter F ((𝓕).P R)) :
    X →ᵃ[ℝ] ℂ :=
  let P := (𝓕).P R
  let := (𝓕).affineP R
  let := (𝓕).finiteTypeP R
  let Hdual := toCharacterDual F i ν R.1
    (H - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H)
  ((complexParameterPairingAt P Hdual).restrictScalars ℝ).toAffineMap.comp
    (a + (parameterConj F P).toAffineMap.comp a' -
      AffineMap.const ℝ X ((2 : ℂ) • halfModulusParameter F P))

set_option maxHeartbeats 1000000 in
/-- Finite affine label families with a nonvanishing witness for each paired exponent
on its relative chamber coweight have a relatively closed exceptional set with dense complement
in the prescribed real parameter subspace. -/
theorem exists_pairedRelativeExponentExceptionalSet_of_affine (Y : Submodule ℝ X)
    {SQ : Finset Roots} (hSQ : (SQ : Set Roots) ⊆ simpleRelativeRoots i ν) (k k' : Idx → ℕ)
    (a : ∀ R : Idx, Fin (k R) → X →ᵃ[ℝ] ComplexCharacterParameter F ((𝓕).P R))
    (a' : ∀ R : Idx, Fin (k' R) → X →ᵃ[ℝ] ComplexCharacterParameter F ((𝓕).P R))
    (hne : ∀ R, R ≤ Q[SQ] → ∀ (j : Fin (k R)) (j' : Fin (k' R)) (α : Roots),
      α ∈ SQ → α ∉ R.1 →
      ∀ H : V T, (∀ β ∈ R.1, eval T β H = 0) →
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H = 0 →
        (∀ β ∈ SQ, β ∉ R.1 → eval T β H = if β = α then 1 else 0) →
        ∃ x ∈ Y, relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) R
          (a R j x) (a' R j' x) H ≠ 0) :
    ∃ Z : Set X, IsClosed ((Y : Set X) ∩ Z) ∧ (Y : Set X) ⊆ closure ((Y : Set X) \ Z) ∧
      ∀ x ∈ Y, x ∉ Z → ∀ R, R ≤ Q[SQ] → ∀ (j : Fin (k R)) (j' : Fin (k' R)) (α : Roots),
        α ∈ SQ → α ∉ R.1 →
        ∀ H : V T, (∀ β ∈ R.1, eval T β H = 0) →
          ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) H = 0 →
          (∀ β ∈ SQ, β ∉ R.1 → eval T β H = if β = α then 1 else 0) →
          relativeTruncatedInnerProductExponent F i ν hG hi hν D (SQ : Set Roots) R
            (a R j x) (a' R j' x) H ≠ 0 := by
  let : Finite Idx := (𝓕).finite_simpleRoots.finite_subsets.to_subtype
  let : ∀ R α, Subsingleton (ChamberCoweight hG hi D SQ R α) :=
    subsingleton_chamberCoweight hG hi hν D hSQ
  let I := Σ R : {R : Idx // R ≤ Q[SQ]}, Σ α : {α : SQ // α.1 ∉ R.1.1},
    Fin (k R.1) × Fin (k' R.1) × ChamberCoweight hG hi D SQ R.1 α.1.1
  let : Finite I := inferInstanceAs (Finite (Σ R : {R : Idx // R ≤ Q[SQ]},
    Σ α : {α : SQ // α.1 ∉ R.1.1},
      Fin (k R.1) × Fin (k' R.1) × ChamberCoweight hG hi D SQ R.1 α.1.1))
  let paired (d : I) := pairedRelativeExponentAffine hG hi hν D SQ d.1.1
    d.2.2.2.2.1 (a d.1.1 d.2.2.1) (a' d.1.1 d.2.2.2.1)
  let Z : Set X := ⋃ d : I, {x | paired d x = 0}
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun d =>
    isClosed_eq (paired d).continuous_of_finiteDimensional continuous_const
  let nonzero (d : I) : Set Y := {x | paired d x.1 ≠ 0}
  have hOpen (d : I) : IsOpen (nonzero d) :=
    isOpen_ne_fun ((paired d).continuous_of_finiteDimensional.comp continuous_subtype_val)
      continuous_const
  have hDense (d : I) : Dense (nonzero d) := by
    rcases d with ⟨⟨R, hR⟩, ⟨⟨α, hαQ⟩, hαR⟩, j, j', ⟨H, hroot, hproj, hdual⟩⟩
    obtain ⟨x, hx, hnx⟩ := hne R hR j j' α hαQ hαR H hroot hproj hdual
    exact dense_ne_zero_affineMap ((paired _).comp Y.subtype.toAffineMap) ⟨⟨x, hx⟩, hnx⟩
  have hDense' := dense_iInter_of_isOpen hOpen hDense
  refine ⟨Z, Y.closed_of_finiteDimensional.inter hZ, ?_, ?_⟩
  · intro x hx
    have hmem := closure_subtype.mp (hDense' ⟨x, hx⟩)
    refine closure_mono ?_ hmem
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    intro hyZ
    obtain ⟨d, hd⟩ := mem_iUnion.mp hyZ
    exact (mem_iInter.mp hy d) hd
  · intro x _ hx R hR j j' α hαQ hαR H hroot hproj hdual hzero
    apply hx
    let d : I := ⟨⟨R, hR⟩, ⟨⟨α, hαQ⟩, hαR⟩, j, j', ⟨H, hroot, hproj, hdual⟩⟩
    exact mem_iUnion.mpr ⟨d, hzero⟩

end Langlands.Global
