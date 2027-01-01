import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryScale
import Langlands.LocalFactor.ArchimedeanPairFactor

/-! # The inversion multiplier in diagonal characters and exponents -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.GeneralLinear
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors
  Langlands.NormalizedIntertwining.Archimedean SelfDualBlocks
  SmoothModel SmoothModel.PhaseCoordinate MatrixFrame RootSpectrum

universe b

variable {n : ℕ} {i j : Fin n}

namespace FlagPair

variable {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel)

/-- On the zero Levi the action has the specified diagonal characters. -/
def HasEntryCharacters (σ : HilbertRepresentation.{0,b} P.pair.zeroLeviSubgroup)
    (χ : Fin n → Kˣ →ₜ* ℂˣ) : Prop :=
  ∀ (g : P.pair.zeroLeviSubgroup) (x : Fin n → Kˣ), g.val.val = Matrix.diagonal (fun k => (x k : K)) →
    ∀ (ℓ : σ.Space →L[ℂ] ℂ) u, ℓ (σ.action g u) = (∏ k, (χ k (x k) : ℂ)) * ℓ u

variable {P} {σ : HilbertRepresentation.{0,b} P.pair.zeroLeviSubgroup} {χ : Fin n → Kˣ →ₜ* ℂˣ}

theorem HasEntryCharacters.coroot (hχ : P.HasEntryCharacters σ χ)
    (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (h : i ≠ j) (ℓ : σ.Space →L[ℂ] ℂ) (x : Kˣ) (hx : ‖(x : K)‖ = 1) (u : σ.Space) :
    ℓ (σ.action (P.entryUnit hu hd h x hx) u) = ((χ i x * (χ j x)⁻¹ : ℂˣ) : ℂ) * ℓ u := by
  let y := fun k => if k = i then x else if k = j then x⁻¹ else 1
  have he : (P.entryUnit hu hd h x hx).val.val = Matrix.diagonal (fun k => (y k : K)) := by
    rw [P.entryUnit_diag]
    congr 1
    funext k
    simp [y,apply_ite Units.val]
  have hv (k) : (χ k (y k) : ℂ) =
      (if k = i then (χ i x : ℂ) else 1) * (if k = j then (↑((χ j x)⁻¹) : ℂ) else 1) := by
    by_cases hi : k = i
    · subst k
      simp [y,h]
    by_cases hj : k = j
    · subst k
      simp [y,h.symm]
    simp [y,hi,hj]
  rw [hχ _ y he ℓ u]
  simp only [hv,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,Units.val_mul]

end FlagPair

variable {a : ℝˣ}

section Real

variable {δ : Fin n → RealCharacterData} (hδ : ∀ k, (δ k).exponent = 0)
  {σ : HilbertRepresentation.{0,b} (glRealComplete n).pair.zeroLeviSubgroup}
  {D : RootSpectrum (glRealComplete n).pair}

/-- The block of the quotient of the two compact characters. -/
def realQuotientBlock (a : ℝˣ) (δ : Fin n → RealCharacterData)
    (hδ : ∀ k, (δ k).exponent = 0) (i j : Fin n) : WallSpectrum :=
  realEntryBlock a ((δ i).mul (δ j).inverse) (by
    change (δ i).exponent + -(δ j).exponent = 0
    rw [hδ,hδ,neg_zero,add_zero])

theorem glReal_entryPinned (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (hχ : (glRealComplete n).HasEntryCharacters σ (fun k => (δ k).character)) (h : i ≠ j) :
    (D.blocks ((glRealDirections n).ray i j)).pinned = (realQuotientBlock a δ hδ i j).pinned := by
  obtain ⟨ε,hε,he,hp⟩ := glReal_entryWeight d hn h
  let g := PhaseCoordinate.real ((glRealComplete n).entryUnit rfl rfl h) a (groundScale a) (groundScale_pos a)
  have w : Weight σ g (realEntryBlock a ε hε) := .real ε hε he
  have w' : Weight σ g (realQuotientBlock a δ hδ i j) := by
    refine .real ((δ i).mul (δ j).inverse) ?_ (hχ.coroot rfl rfl h)
    change (δ i).exponent + -(δ j).exponent = 0
    rw [hδ,hδ,neg_zero,add_zero]
  rw [hp,w.unique w' hn]

/-- Pinned factors for the inversions of `p`, in diagonal exponent coordinates. -/
def realEntryProduct (a : ℝˣ) (δ : Fin n → RealCharacterData)
    (hδ : ∀ k, (δ k).exponent = 0) (p : Equiv.Perm (Fin n)) (u : Fin n → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions n p,
    (realQuotientBlock a δ hδ ij.1 ij.2).pinned (u ij.1 - u ij.2)

theorem glReal_inversionMultiplier (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (hχ : (glRealComplete n).HasEntryCharacters σ (fun k => (δ k).character))
    (p : Equiv.Perm (Fin n)) (B : EntryFrame (glRealComplete n).pair (read 1))
    (z : (glRealComplete n).pair.ComplexDual) :
    (glRealDirections n).inversionMultiplier p D B (groundScale a) z =
      realEntryProduct a δ hδ p ((glRealComplete n).entryCoordinates rfl rfl z) := by
  refine Finset.prod_congr rfl ?_
  rintro ⟨i,j⟩ hij
  rw [mem_permutationInversions_iff] at hij
  have h : i ≠ j := hij.1.ne
  have hz := (glRealComplete n).entryCoordinates_axis rfl rfl
    (fun q => (glReal_based (complete_based q)).1) d z h
  change z (D.axis ((glRealDirections n).ray i j)) = _ at hz
  dsimp only [LinearDirections.pairFactor]
  rw [glReal_entryScale_one d B h, glReal_entryPinned hδ d hn hχ h,hz]
  simp

end Real

section Complex

variable {δ : Fin n → ComplexCharacterData} (hδ : ∀ k, (δ k).exponent = 0)
  {σ : HilbertRepresentation.{0,b} (glComplexComplete n).pair.zeroLeviSubgroup}
  {D : RootSpectrum (glComplexComplete n).pair}

/-- The block of the quotient of the two compact characters. -/
def complexQuotientBlock (a : ℝˣ) (δ : Fin n → ComplexCharacterData)
    (hδ : ∀ k, (δ k).exponent = 0) (i j : Fin n) : WallSpectrum :=
  complexEntryBlock a ((δ i).mul (δ j).inverse) (by
    change (δ i).exponent + -(δ j).exponent = 0
    rw [hδ,hδ,neg_zero,add_zero])

theorem glComplex_entryPinned (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (hχ : (glComplexComplete n).HasEntryCharacters σ (fun k => (δ k).character)) (h : i ≠ j) :
    (D.blocks ((glComplexDirections n).ray i j)).pinned = (complexQuotientBlock a δ hδ i j).pinned := by
  obtain ⟨ε,hε,he,hp⟩ := glComplex_entryWeight d hn h
  let g := PhaseCoordinate.complex ((glComplexComplete n).entryUnit rfl rfl h) (realToComplex a) (groundScale a ^ 2)
    (pow_pos (groundScale_pos a) _)
  have w : Weight σ g (complexEntryBlock a ε hε) := .complex ε hε he
  have w' : Weight σ g (complexQuotientBlock a δ hδ i j) := by
    refine .complex ((δ i).mul (δ j).inverse) ?_ (hχ.coroot rfl rfl h)
    change (δ i).exponent + -(δ j).exponent = 0
    rw [hδ,hδ,neg_zero,add_zero]
  rw [hp,w.unique w' hn]

/-- Pinned factors for the inversions of `p`, in diagonal exponent coordinates. -/
def complexEntryProduct (a : ℝˣ) (δ : Fin n → ComplexCharacterData)
    (hδ : ∀ k, (δ k).exponent = 0) (p : Equiv.Perm (Fin n)) (u : Fin n → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions n p,
    (complexQuotientBlock a δ hδ ij.1 ij.2).pinned (u ij.1 - u ij.2)

theorem glComplex_inversionMultiplier (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (hχ : (glComplexComplete n).HasEntryCharacters σ (fun k => (δ k).character))
    (p : Equiv.Perm (Fin n)) (B : EntryFrame (glComplexComplete n).pair (read 1))
    (z : (glComplexComplete n).pair.ComplexDual) :
    (glComplexDirections n).inversionMultiplier p D B (complexLebesgueScale (realToComplex a)) z =
      complexEntryProduct a δ hδ p ((glComplexComplete n).entryCoordinates rfl rfl z) := by
  refine Finset.prod_congr rfl ?_
  rintro ⟨i,j⟩ hij
  rw [mem_permutationInversions_iff] at hij
  have h : i ≠ j := hij.1.ne
  have hz := (glComplexComplete n).entryCoordinates_axis rfl rfl
    (fun q => (glComplex_based (complete_based q)).1) d z h
  change z (D.axis ((glComplexDirections n).ray i j)) = _ at hz
  dsimp only [LinearDirections.pairFactor]
  rw [glComplex_entryScale_one d B h, glComplex_entryPinned hδ d hn hχ h,hz]
  simp

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
