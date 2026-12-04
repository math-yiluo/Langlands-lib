import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Sections of the rational Harris Betti sheaf -/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Points" => (C.Domain × Gf)
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "q" => cmHarrisComplexProjection D C U
local notation "P" => cmHarrisLocalSystemPresheaf D C ρ U
local notation "Q(" O ")" => q ⁻¹' (O : Set Sh)

private def cmHarrisBettiPreimageOpen (O : Opens Sh) : Opens Points :=
  ⟨Q(O), O.isOpen.preimage (continuous_cmHarrisComplexProjection D C U)⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The locally constant equivariant sections satisfy the sheaf condition on the actual
level space. A section is glued pointwise over the preimage of the cover. -/
theorem cmHarrisLocalSystemPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (P : TopCat.Presheaf (ModuleCat.{0} K) Sh) := by
  classical
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (P : TopCat.Presheaf (ModuleCat.{0} K) Sh)).mpr ?_
  intro I O s hs
  have covers (x : Q((iSup O : Opens Sh))) : ∃ i : I, q x.val ∈ O i := Opens.mem_iSup.mp x.property
  let chooseOpen (x : Q((iSup O : Opens Sh))) := Classical.choose (covers x)
  let value (x : Q((iSup O : Opens Sh))) : W := (s (chooseOpen x)).val ⟨x.val, Classical.choose_spec (covers x)⟩
  have value_eq (x : Q((iSup O : Opens Sh))) (i : I) (hx : q x.val ∈ O i) :
      value x = (s i).val ⟨x.val, hx⟩ := by
    let y : Q((O (chooseOpen x) ⊓ O i : Opens Sh)) := ⟨x.val, Classical.choose_spec (covers x), hx⟩
    exact congrArg (fun t : (P).obj (op (O (chooseOpen x) ⊓ O i)) => t.val y) (hs (chooseOpen x) i)
  have hLC : IsLocallyConstant value := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let i := chooseOpen x
    let x' : Q(O i) := ⟨x.val, Classical.choose_spec (covers x)⟩
    let incl : Q(O i) → Q((iSup O : Opens Sh)) := Set.inclusion (Set.preimage_mono (le_iSup O i))
    have hle : cmHarrisBettiPreimageOpen D C U (O i) ≤ cmHarrisBettiPreimageOpen D C U (iSup O) :=
      fun z hz => (le_iSup O i : O i ≤ iSup O) hz
    have hIncl : IsOpenEmbedding incl := Opens.isOpenEmbedding_of_le hle
    obtain ⟨V, hV, hxV, hv⟩ := (s i).property.1.exists_open x'
    refine ⟨incl '' V, hIncl.isOpenMap _ hV, ⟨x', hxV, rfl⟩, ?_⟩
    rintro y ⟨y', hy', rfl⟩
    rw [value_eq (incl y') i y'.property, value_eq x i x'.property]
    exact hv y' hy'
  have hEquiv (x y : Q((iSup O : Opens Sh))) (γ : D.rationalInvolution.similitudes) (k : Gf)
      (hk : k ∈ (CompactOpenLevel.inverseOpposite U.obj).subgroup) (h₁ : y.val.1 = γ • x.val.1)
      (h₂ : y.val.2 = D.rationalInvolution.finiteAdelicDiagonal γ * x.val.2 * k) :
      value y = cmHarrisRationalAction D ρ γ (value x) := by
    obtain ⟨i, hi⟩ := covers x
    have hxy : q x.val = q y.val := (LevelSpace.mk_eq_mk
      (ι := D.rationalInvolution.finiteAdelicDiagonal) _ _ _).mpr ⟨γ, k, hk, h₁, h₂⟩
    have hi' : q y.val ∈ O i := hxy ▸ hi
    rw [value_eq x i hi, value_eq y i hi']
    exact (s i).property.2 ⟨x.val, hi⟩ ⟨y.val, hi'⟩ γ k hk h₁ h₂
  let t : (P).obj (op (iSup O)) := ⟨value, hLC, hEquiv⟩
  refine ⟨t, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact value_eq ⟨x.val, le_iSup O i x.property⟩ i x.property
  · intro t' ht'
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := covers x
    have h := congrArg (fun r : (P).obj (op (O i)) => r.val ⟨x.val, hi⟩) (ht' i)
    exact h.trans (value_eq x i hi).symm

/-- The underlying presheaf of the Library's Betti sheaf is the presheaf of locally
constant equivariant functions. The inverse map is its sheafification unit. -/
def cmHarrisLocalSystemPresheafIso : (cmHarrisLocalSystem D C ρ U).obj ≅ P :=
  (isoSheafify (Opens.grothendieckTopology Sh) (cmHarrisLocalSystemPresheaf_isSheaf D C ρ U)).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
