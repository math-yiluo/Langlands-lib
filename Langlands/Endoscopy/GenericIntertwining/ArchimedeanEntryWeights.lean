import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryRays

/-! # The compact character on each two-entry diagonal -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis RootFourier
  ArchimedeanFactors SmoothModel SmoothModel.PhaseCoordinate Module

universe b

namespace SmoothModel.RootSpectrum.Detected

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {D : RootSpectrum S} {a : ℝˣ}
  {σ : HilbertRepresentation S.zeroLeviSubgroup} {α : Dual ℝ S.splitPart}

/-- Use specified coordinates with the same two root images. Conjugating the
circle can dualize the block, but leaves the pinned function unchanged. -/
theorem read_weight (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (hα : α ∈ S.rootDirections.roots) {g : PhaseCoordinate S.zeroLeviSubgroup}
    (hg : Images (S.rayExp α) (S.rayExp (-α)) g) (ho : g.Over a) (hs : g.SelfDual) :
    ∃ L, Weight σ g L ∧ (D.blocks α).pinned = L.pinned := by
  obtain ⟨f,p,w⟩ := d α hα
  rcases hg.compare p.images ho p.ground hs p.measure with e|e
  · exact ⟨_,e.symm ▸ w,rfl⟩
  · exact ⟨_,e.symm ▸ w.opposite,funext fun z => (w.pinned_dual p.ground hn z).symm⟩

end SmoothModel.RootSpectrum.Detected

namespace ClassicalForm.FlagPair

open LinearSL2

variable {n : ℕ} {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) {i j : Fin n}

/-- The norm-one coroot in the zero Levi at a pair of distinct entries. -/
def entryUnit (hU : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (h : i ≠ j) (x : Kˣ) (hx : ‖(x : K)‖ = 1) : P.pair.zeroLeviSubgroup :=
  ⟨embed h (sl2Diag x),by
    rw [P.mem_zeroLevi_iff_norm completeLabel_strictMono.injective hd,hU,
      MonoidHom.id_apply,embed_diag]
    refine ⟨Matrix.isDiag_diagonal _,?_⟩
    intro k
    rw [Matrix.diagonal_apply_eq]
    split_ifs <;> simp [Units.val_inv_eq_inv_val,hx]⟩

theorem entryUnit_diag (hU : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
    (h : i ≠ j) (x : Kˣ) (hx : ‖(x : K)‖ = 1) :
    (P.entryUnit hU hd h x hx).val.val =
      Matrix.diagonal (fun k => if k = i then (x : K) else if k = j then (↑(x⁻¹) : K) else 1) :=
  embed_diag h x

end ClassicalForm.FlagPair

namespace ClassicalForm

variable {n : ℕ} {a : ℝˣ} {i j : Fin n}

def realEntryBlock (a : ℝˣ) (d : RealCharacterData) (hd : d.exponent = 0) : WallSpectrum :=
  ⟨[(1,.real a (groundScale a) (groundScale_pos a) (RealBlocks.singleCharacter d (by simp [hd])))]⟩

def complexEntryBlock (a : ℝˣ) (d : ComplexCharacterData) (hd : d.exponent = 0) : WallSpectrum :=
  ⟨[(1,.complex (realToComplex a) (groundScale a ^ 2) (pow_pos (groundScale_pos a) _)
    (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩

theorem glReal_entryWeight {σ : HilbertRepresentation.{0,b} (glRealComplete n).pair.zeroLeviSubgroup}
    {D : RootSpectrum (glRealComplete n).pair} (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (h : i ≠ j) :
    ∃ (δ : RealCharacterData) (hδ : δ.exponent = 0),
      (∀ (ℓ : σ.Space →L[ℂ] ℂ) x hx u,
        ℓ (σ.action ((glRealComplete n).entryUnit rfl rfl h x hx) u) = (δ.character x : ℂ) * ℓ u) ∧
      (D.blocks ((glRealDirections n).ray i j)).pinned = (realEntryBlock a δ hδ).pinned := by
  let P := glRealComplete n
  let g := PhaseCoordinate.real (P.entryUnit rfl rfl h) a (groundScale a) (groundScale_pos a)
  have hr : P.entryRay i j ∈ P.pair.rootDirections.roots :=
    ⟨_,P.entryWeight_root rfl (ArchimedeanGLFactor.mem_glLie _ rfl) h,rfl⟩
  have e : Images (P.pair.rayExp (P.entryRay i j)) (P.pair.rayExp (-P.entryRay i j)) g :=
    .real (P.entry_images rfl rfl (glRealDirections n) (fun _ _ => rfl) h) (fun _ _ => rfl)
  obtain ⟨L,w,hp⟩ := d.read_weight hn hr e rfl (groundScale_sq a)
  unfold g at w
  cases w with
  | real δ hδ hw => exact ⟨δ,hδ,hw,hp⟩

theorem glComplex_entryWeight {σ : HilbertRepresentation.{0,b} (glComplexComplete n).pair.zeroLeviSubgroup}
    {D : RootSpectrum (glComplexComplete n).pair} (d : D.Detected σ a) (hn : Nontrivial σ.Space)
    (h : i ≠ j) :
    ∃ (δ : ComplexCharacterData) (hδ : δ.exponent = 0),
      (∀ (ℓ : σ.Space →L[ℂ] ℂ) x hx u,
        ℓ (σ.action ((glComplexComplete n).entryUnit rfl rfl h x hx) u) = (δ.character x : ℂ) * ℓ u) ∧
      (D.blocks ((glComplexDirections n).ray i j)).pinned = (complexEntryBlock a δ hδ).pinned := by
  let P := glComplexComplete n
  let g := PhaseCoordinate.complex (P.entryUnit rfl rfl h) (realToComplex a) (groundScale a ^ 2)
    (pow_pos (groundScale_pos a) _)
  have hr : P.entryRay i j ∈ P.pair.rootDirections.roots :=
    ⟨_,P.entryWeight_root rfl (ArchimedeanGLFactor.mem_glLie _ rfl) h,rfl⟩
  have e : Images (P.pair.rayExp (P.entryRay i j)) (P.pair.rayExp (-P.entryRay i j)) g :=
    .complex (P.entry_images rfl rfl (glComplexDirections n) (fun _ _ => rfl) h) (fun _ _ => rfl)
  have hs : g.SelfDual := by
    change ((groundScale a ^ 2 : NNReal) : ℝ) = ‖((a : ℝ) : ℂ)‖
    rw [NNReal.coe_pow,groundScale_sq,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨L,w,hp⟩ := d.read_weight hn hr e rfl hs
  unfold g at w
  cases w with
  | complex δ hδ hw => exact ⟨δ,hδ,hw,hp⟩

end ClassicalForm
end Langlands.Endoscopy.GenericIntertwining
