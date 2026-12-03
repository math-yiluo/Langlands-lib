import Langlands.Covering.KazhdanPatterson.BlockPowerComparison
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Group.GL.ReverseBlocks
import Langlands.Representation.Classification.Segments
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # Reversal of uniform covered Levi blocks on determinant powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe uF uA

section Ratio

variable {G L : Type*} [Group G] [Group L] {A : Type uA} [CommGroup A]
  {γ : CentralTwoCocycle G A} {σ : CentralTwoCocycle L A}
  (f g : γ.Extension →* σ.Extension)
  (hproj : ∀ x, projection σ (f x) = projection σ (g x))

private def extensionHomRatio : γ.Extension →* A where
  toFun x := (f x).left / (g x).left
  map_one' := by simp
  map_mul' x y := by
    change (f (x * y)).left / (g (x * y)).left =
      ((f x).left / (g x).left) * ((f y).left / (g y).left)
    rw [map_mul, map_mul]
    change ((f x).left * (f y).left * σ ((f x).right, (f y).right)) /
      ((g x).left * (g y).left * σ ((g x).right, (g y).right)) = _
    have hx : (f x).right = (g x).right := hproj x
    have hy : (f y).right = (g y).right := hproj y
    rw [hx, hy, mul_div_mul_right_eq_div, div_mul_div_comm]

variable (hcoeff : ∀ a, f (inl γ a) = g (inl γ a))

include hcoeff in
private theorem extensionHomRatio_inl (a : A) :
    extensionHomRatio f g hproj (inl γ a) = 1 :=
  div_eq_one.mpr (congrArg NormalizedTwoCocycle.Extension.left (hcoeff a))

private def extensionBaseCharacter : G →* A where
  toFun x := extensionHomRatio f g hproj (sectionMap γ x)
  map_one' := map_one (extensionHomRatio f g hproj)
  map_mul' x y := by
    rw [← map_mul, NormalizedTwoCocycle.Extension.sectionMap_mul, map_mul,
      extensionHomRatio_inl f g hproj hcoeff, one_mul]

private theorem extensionBaseCharacter_projection (x : γ.Extension) :
    extensionBaseCharacter f g hproj hcoeff (projection γ x) =
      extensionHomRatio f g hproj x := by
  change extensionHomRatio f g hproj (sectionMap γ x.right) = _
  conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap γ x]
  rw [map_mul, extensionHomRatio_inl f g hproj hcoeff, one_mul]

end Ratio

private theorem rev_mulSingle {d : ℕ} {H : Type*} [One H] (i j : Fin d) (x : H) :
    Pi.mulSingle (M := fun _ : Fin d => H) i x j.rev =
      Pi.mulSingle (M := fun _ : Fin d => H) i.rev x j := by
  by_cases hj : j = i.rev
  · subst j
    rw [Fin.rev_rev, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have hj' : j.rev ≠ i := fun h =>
      hj (Fin.rev_injective (h.trans (Fin.rev_rev i).symm))
    rw [Pi.mulSingle_eq_of_ne hj', Pi.mulSingle_eq_of_ne hj]

section Reversal

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {l r : ℕ} (hr : 0 < r)

local notation "B" => BlockShape.uniform l r hr

/-- In a uniform shape, block reversal conjugates a block diagonal matrix by
reversing its tuple of entries and retaining the coordinates inside each block. -/
theorem uniform_reverseMatrix_conj_leviEmbedding (x : (B).Levi F) :
    MulAut.conj ((B).reverseMatrix F) ((B).leviEmbedding F x) =
      (B).leviEmbedding F (fun i => x i.rev) := by
  apply Units.ext
  ext a b
  obtain ⟨⟨i, u⟩, rfl⟩ := (B).indexEquiv.surjective a
  obtain ⟨⟨j, v⟩, rfl⟩ := (B).indexEquiv.surjective b
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  change MulAut.conj ((B).reverseMatrix F) ((B).leviEmbedding F x)
      ((B).index i.rev u) ((B).index j.rev v) =
    (B).leviEmbedding F (fun k => x k.rev) ((B).index i.rev u) ((B).index j.rev v)
  rw [(B).reverseMatrix_conjugate_entry]
  let x' : (B).reverse.Levi F := fun k => x k
  let y : (B).Levi F := fun k => x k.rev
  change (B).reverse.leviEmbedding F x' ((B).reverse.index i u) ((B).reverse.index j v) =
    (B).leviEmbedding F y ((B).index i.rev u) ((B).index j.rev v)
  by_cases hij : i = j
  · subst j
    calc
      _ = x i u v := (B).reverse.leviEmbedding_apply_same F x' i u v
      _ = y i.rev u v := by
        change x i u v = x i.rev.rev u v
        rw [Fin.rev_rev]
      _ = _ := ((B).leviEmbedding_apply_same F y i.rev u v).symm
  · exact ((B).reverse.leviEmbedding_apply_ne F x' (i := i) (j := j) u v hij).trans
      ((B).leviEmbedding_apply_ne F y (i := i.rev) (j := j.rev) u v
        (Fin.rev_injective.ne hij)).symm

private theorem uniform_reverseMatrix_conj_mem_levi (x : GeneralLinear (l * r) F) :
    MulAut.conj ((B).reverseMatrix F) x ∈ (B).leviSubgroup F ↔
      x ∈ (B).leviSubgroup F := by
  constructor
  · rintro ⟨b, hb⟩
    let b' : (B).Levi F := fun i => b i.rev
    refine ⟨b', (MulAut.conj ((B).reverseMatrix F)).injective ?_⟩
    have he : (fun i : Fin (B).length => b' i.rev) = b := by
      funext i
      change b i.rev.rev = b i
      rw [Fin.rev_rev]
    exact (uniform_reverseMatrix_conj_leviEmbedding hr b').trans
      ((congrArg ((B).leviEmbedding F) he).trans hb)
  · rintro ⟨b, rfl⟩
    exact ⟨fun i => b i.rev, (uniform_reverseMatrix_conj_leviEmbedding hr b).symm⟩

variable (σ : CentralTwoCocycle (GeneralLinear (l * r) F) A)

/-- Every lift of the uniform block reversal normalizes the actual covered Levi. -/
theorem uniform_reverseLift_leviMembership {g : σ.Extension}
    (hg : projection σ g = (B).reverseMatrix F) :
    ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ := by
  intro x
  have h (y : σ.Extension) :
      g * y * g⁻¹ ∈ leviPreimage B σ ↔ y ∈ leviPreimage B σ := by
    change projection σ (g * y * g⁻¹) ∈ (B).leviSubgroup F ↔
      projection σ y ∈ (B).leviSubgroup F
    rw [map_mul, map_mul, map_inv, hg]
    exact uniform_reverseMatrix_conj_mem_levi hr (projection σ y)
  have hx := h (g⁻¹ * x * g)
  have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rwa [he] at hx

private theorem uniform_reverseMatrix_conj_leviBlockInclusion
    (i : Fin (B).length) (x : GeneralLinear r F) :
    MulAut.conj ((B).reverseMatrix F) ((B).leviEmbedding F (leviBlockInclusion B i x)) =
      (B).leviEmbedding F (leviBlockInclusion B i.rev x) := by
  rw [uniform_reverseMatrix_conj_leviEmbedding hr]
  apply congrArg ((B).leviEmbedding F)
  funext j
  exact rev_mulSingle i j x

variable (κ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)

private abbrev UniformBlockComparison :=
  NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun _ => κ) H c) σ
    (MonoidHom.id A) ((B).leviEmbedding F)

private def uniformBlockInclusion (m : UniformBlockComparison hr σ κ H c) (i : Fin (B).length) :
    ((κ.pointwiseMul (determinantTwist H c)).Extension) →* σ.Extension := by
  exact (leviPreimage B σ).subtype.comp (coveredLeviBlockInclusion B σ (fun _ => κ) H c m i)

private theorem uniformBlockInclusion_inl (m : UniformBlockComparison hr σ κ H c)
    (i : Fin (B).length) (a : A) :
    uniformBlockInclusion hr σ κ H c m i (inl _ a) = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B (fun _ => κ) H c i (inl _ a)) = _
  have h : twistedBlockInclusion B (fun _ => κ) H c i (inl _ a) = inl _ a :=
    NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  rw [h, NormalizedTwoCocycle.MapData.toMonoidHom_inl, MonoidHom.id_apply]

set_option maxHeartbeats 1500000 in
/-- On each determinant-power factor, conjugation by a lift of the uniform block reversal
is exactly the comparison into the reversed block. -/
theorem uniform_reverseLift_coveredLeviBlockInclusion
    (m : UniformBlockComparison hr σ κ H c)
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    {g : σ.Extension} (hg : projection σ g = (B).reverseMatrix F)
    (i : Fin (B).length) (x : powerFactorPreimage B e (fun _ => κ) H c i) :
    g * (coveredLeviBlockInclusion B σ (fun _ => κ) H c m i x.val).val * g⁻¹ =
      (coveredLeviBlockInclusion B σ (fun _ => κ) H c m i.rev x.val).val := by
  let γ := κ.pointwiseMul (determinantTwist H c)
  let f := (MulAut.conj g).toMonoidHom.comp (uniformBlockInclusion hr σ κ H c m i)
  let f' := uniformBlockInclusion hr σ κ H c m i.rev
  have hproj (y : γ.Extension) : projection σ (f y) = projection σ (f' y) := by
    change projection σ (g * uniformBlockInclusion hr σ κ H c m i y * g⁻¹) =
      (B).leviEmbedding F (leviBlockInclusion B i.rev y.right)
    rw [map_mul, map_mul, map_inv, hg]
    exact uniform_reverseMatrix_conj_leviBlockInclusion hr i y.right
  have hcoeff (a : A) : f (inl γ a) = f' (inl γ a) := by
    change g * uniformBlockInclusion hr σ κ H c m i (inl γ a) * g⁻¹ =
      uniformBlockInclusion hr σ κ H c m i.rev (inl γ a)
    rw [uniformBlockInclusion_inl, uniformBlockInclusion_inl]
    rw [Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g, mul_assoc, mul_inv_cancel, mul_one]
  let χ := extensionBaseCharacter f f' hproj hcoeff
  let ψ : (B).Levi F →* A :=
    χ.comp (Pi.evalMonoidHom (fun _ : Fin (B).length => GeneralLinear r F) i)
  let a : determinantPowerSubgroup e r F := ⟨x.val.right, x.property⟩
  let t : BlockPowerLevi B e F :=
    Pi.mulSingle (M := fun _ : Fin (B).length => determinantPowerSubgroup e r F) i a
  have htest := DFunLike.congr_fun (blockPowerInclusion_character_eq_one B e he hexp ψ) t
  change χ (t i).val = 1 at htest
  have ht : t i = a :=
    Pi.mulSingle_eq_same (M := fun _ : Fin (B).length => determinantPowerSubgroup e r F) i a
  have hχ : χ a.val = 1 :=
    (congrArg (fun y : determinantPowerSubgroup e r F => χ y.val) ht).symm.trans htest
  have hRatio :=
    (extensionBaseCharacter_projection f f' hproj hcoeff (show γ.Extension from x.val)).symm.trans hχ
  change (f x.val).left / (f' x.val).left = 1 at hRatio
  change f x.val = f' x.val
  exact NormalizedTwoCocycle.Extension.ext (div_eq_one.mp hRatio) (hproj x.val)

set_option maxHeartbeats 1500000 in
/-- On the determinant-power product presentation, a lift of the uniform block reversal
acts by reversing the factor tuple. -/
theorem uniform_reverseLift_powerProjection
    (m : UniformBlockComparison hr σ κ H c)
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1) (hl : 0 < l)
    {g : σ.Extension} (hg : projection σ g = (B).reverseMatrix F)
    (x : ∀ i, powerFactorPreimage B e (fun _ => κ) H c i) :
    let p := localAmbientPowerPresentation B e (fun _ => κ) H c σ m hexp hl
    g * (coveredLeviPowerEquiv B e σ (p.projection x)).val.val * g⁻¹ =
      (coveredLeviPowerEquiv B e σ (p.projection (fun i => x i.rev))).val.val := by
  let p := localAmbientPowerPresentation B e (fun _ => κ) H c σ m hexp hl
  let ι := (leviPreimage B σ).subtype.comp
    ((coveredLeviPowerSubgroup B e σ).subtype.comp
      ((coveredLeviPowerEquiv B e σ).toMonoidHom.comp p.projection))
  let rev := FiniteTensor.reindexGroup
    (fun i => powerFactorPreimage B e (fun _ => κ) H c i) Fin.revPerm
  have h : (MulAut.conj g).toMonoidHom.comp ι = ι.comp rev.toMonoidHom := by
    apply MonoidHom.pi_ext
    intro i y
    have hreindex (j : Fin (B).length) :
        (Pi.mulSingle i y : ∀ k, powerFactorPreimage B e (fun _ => κ) H c k) j.rev =
          (Pi.mulSingle i.rev y : ∀ k, powerFactorPreimage B e (fun _ => κ) H c k) j := by
      exact rev_mulSingle i j y
    change g * (coveredLeviPowerEquiv B e σ (p.projection (Pi.mulSingle i y))).val.val * g⁻¹ =
      (coveredLeviPowerEquiv B e σ
        (p.projection (fun j => (Pi.mulSingle i y : ∀ k,
          powerFactorPreimage B e (fun _ => κ) H c k) j.rev))).val.val
    erw [funext hreindex, coveredLeviPowerEquiv_projection_mulSingle,
      coveredLeviPowerEquiv_projection_mulSingle]
    exact uniform_reverseLift_coveredLeviBlockInclusion hr σ κ H c m e he hexp hg i y
  exact DFunLike.congr_fun h x

end Reversal

end Langlands.KazhdanPatterson
