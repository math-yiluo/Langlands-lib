import Langlands.Endoscopy.TwistedGL.RightRectangleTransport

/-! # Descent of block equivalences to the row images -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis

universe uF uV

section SubrepresentationEquiv

variable {G : Type*} [Monoid G] {X' X V W : Type*} [AddCommGroup X'] [Module ℂ X']
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ξ' : Representation ℂ G X'} {ξ : Representation ℂ G X}
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

/-- An equivalence `φ` with `φ ∘ L' = L ∘ U` for an equivalence `U` maps the range of `L'`
onto the range of `L`. -/
theorem map_range_of_comm (φ : ρ.Equiv τ) (L' : ξ'.IntertwiningMap ρ) (L : ξ.IntertwiningMap τ)
    (U : ξ'.Equiv ξ) (h : ∀ x, φ (L' x) = L (U x)) :
    L'.range.toSubmodule.map (φ.toLinearEquiv : V →ₗ[ℂ] W) = L.range.toSubmodule := by
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨U x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨L' (U.symm x), ⟨_, rfl⟩, (h (U.symm x)).trans (congrArg L (U.apply_symm_apply x))⟩

/-- The restriction of `φ` to the ranges of `L'` and `L`, when `φ ∘ L' = L ∘ U`. -/
def subrepresentationEquivOfComm (φ : ρ.Equiv τ) (L' : ξ'.IntertwiningMap ρ)
    (L : ξ.IntertwiningMap τ) (U : ξ'.Equiv ξ) (h : ∀ x, φ (L' x) = L (U x)) :
    L'.range.toRepresentation.Equiv L.range.toRepresentation :=
  Representation.Equiv.mk (φ.toLinearEquiv.ofSubmodules _ _ (map_range_of_comm φ L' L U h))
    (fun g => LinearMap.ext fun x => Subtype.ext
      (Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g x.1))

theorem subrepresentationEquivOfComm_rangeRestrict (φ : ρ.Equiv τ) (L' : ξ'.IntertwiningMap ρ)
    (L : ξ.IntertwiningMap τ) (U : ξ'.Equiv ξ) (h : ∀ x, φ (L' x) = L (U x)) (x : X') :
    (subrepresentationEquivOfComm φ L' L U h).toLinearEquiv
        (L'.toLinearMap.rangeRestrict x : L'.range.toSubmodule) =
      (L.toLinearMap.rangeRestrict (U x) : L.range.toSubmodule) :=
  Subtype.ext (h x)

end SubrepresentationEquiv

section BlockImageEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {n : ℕ} {D : BlockShape n} {ρ' ρ : Blocks.{uF, uV} T D}

/-- The equivalence of the permuted products induced from the real exponents, obtained by
inducing the permuted block equivalences. -/
def permutedProductEquiv (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation) :
    letI := T.topology
    (T.twistedProductInduced (permutedShape D σ) (permutedBlocks σ ρ')
        (fun i => u (σ⁻¹ i))).representation.Equiv
      (T.twistedProductInduced (permutedShape D σ) (permutedBlocks σ ρ)
        (fun i => u (σ⁻¹ i))).representation :=
  letI := T.topology
  (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ') (fun i => u (σ⁻¹ i))).trans
    ((inducedBlockEquiv (B := permutedShape D σ) (π' := permutedBlocks σ ρ')
      (π := permutedBlocks σ ρ) (fun i => e (σ⁻¹ i))
      (permutedParameter σ (fun j => (u j : ℂ)))).trans
      (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))).symm)

theorem permutedProductEquiv_apply (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation)
    (y : T.twistedProductInduced (permutedShape D σ) (permutedBlocks σ ρ') (fun i => u (σ⁻¹ i))) :
    letI := T.topology
    permutedProductEquiv T σ u e y =
      (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))).symm
        (inducedBlockMap (B := permutedShape D σ) (π := permutedBlocks σ ρ')
          (π' := permutedBlocks σ ρ) (fun i => (e (σ⁻¹ i)).toIntertwiningMap)
          (permutedParameter σ (fun j => (u j : ℂ)))
          (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ') (fun i => u (σ⁻¹ i)) y)) :=
  rfl

/-- The equivalence of the products induced from the real exponents, obtained by inducing
the block equivalences. -/
def productEquiv (u : Fin D.length → ℝ)
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation) :
    letI := T.topology
    (T.twistedProductInduced D ρ' u).representation.Equiv
      (T.twistedProductInduced D ρ u).representation :=
  letI := T.topology
  (yEquiv T D ρ' u).trans ((inducedBlockEquiv e (fun j => (u j : ℂ))).trans (yEquiv T D ρ u).symm)

theorem productEquiv_apply (u : Fin D.length → ℝ)
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation)
    (x : T.twistedProductInduced D ρ' u) :
    letI := T.topology
    productEquiv T u e x = (yEquiv T D ρ u).symm
      (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ))
        (yEquiv T D ρ' u x)) :=
  rfl

theorem blockLocalValue_apply {κ : Blocks.{uF, uV} T D} (σ : Equiv.Perm (Fin D.length))
    (u : Fin D.length → ℝ) (Q : RationalFamily κ (permutedBlocks σ κ) id (permutedParameter σ))
    (x : T.twistedProductInduced D κ u) :
    letI := T.topology
    blockLocalValue T D κ σ u Q x =
      (yEquiv T (permutedShape D σ) (permutedBlocks σ κ) (fun i => u (σ⁻¹ i))).symm
        (Q.value (fun j => (u j : ℂ)) (yEquiv T D κ u x)) :=
  rfl

theorem blockImageIncl_blockImageQuot {κ : Blocks.{uF, uV} T D} (σ : Equiv.Perm (Fin D.length))
    (u : Fin D.length → ℝ) (Q : RationalFamily κ (permutedBlocks σ κ) id (permutedParameter σ))
    (x : T.twistedProductInduced D κ u) :
    blockImageIncl T D κ σ u Q (blockImageQuot T D κ σ u Q x) = blockLocalValue T D κ σ u Q x :=
  rfl

set_option maxHeartbeats 400000 in
theorem permutedProductEquiv_blockLocalValue (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (Q' : RationalFamily ρ' (permutedBlocks σ ρ') id (permutedParameter σ))
    (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation)
    (hnat : ∀ f, letI := T.topology
      Q.value (fun j => (u j : ℂ))
          (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ)) f) =
        inducedBlockMap (B := permutedShape D σ) (π := permutedBlocks σ ρ')
          (π' := permutedBlocks σ ρ) (fun i => (e (σ⁻¹ i)).toIntertwiningMap)
          (permutedParameter σ (fun j => (u j : ℂ))) (Q'.value (fun j => (u j : ℂ)) f))
    (x : T.twistedProductInduced D ρ' u) :
    permutedProductEquiv T σ u e (blockLocalValue T D ρ' σ u Q' x) =
      blockLocalValue T D ρ σ u Q (productEquiv T u e x) := by
  let := T.topology
  have h₁ := (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ') (fun i => u (σ⁻¹ i))).apply_symm_apply
    (Q'.value (fun j => (u j : ℂ)) (yEquiv T D ρ' u x))
  have h₂ := (yEquiv T D ρ u).apply_symm_apply
    (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ)) (yEquiv T D ρ' u x))
  rw [blockLocalValue_apply T σ u Q', blockLocalValue_apply T σ u Q, permutedProductEquiv_apply,
    productEquiv_apply]
  refine congrArg (yEquiv T (permutedShape D σ) (permutedBlocks σ ρ) (fun i => u (σ⁻¹ i))).symm ?_
  refine (congrArg (inducedBlockMap (B := permutedShape D σ) (π := permutedBlocks σ ρ')
      (π' := permutedBlocks σ ρ) (fun i => (e (σ⁻¹ i)).toIntertwiningMap)
      (permutedParameter σ (fun j => (u j : ℂ)))) h₁).trans ?_
  refine (hnat _).symm.trans ?_
  exact congrArg (Q.value (fun j => (u j : ℂ))) h₂.symm

set_option maxHeartbeats 100000 in
/-- The equivalence of the images of the values at the real exponents, restricted from
`permutedProductEquiv`. -/
def blockImageEquiv (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (Q' : RationalFamily ρ' (permutedBlocks σ ρ') id (permutedParameter σ))
    (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation)
    (hnat : ∀ f, letI := T.topology
      Q.value (fun j => (u j : ℂ))
          (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ)) f) =
        inducedBlockMap (B := permutedShape D σ) (π := permutedBlocks σ ρ')
          (π' := permutedBlocks σ ρ) (fun i => (e (σ⁻¹ i)).toIntertwiningMap)
          (permutedParameter σ (fun j => (u j : ℂ))) (Q'.value (fun j => (u j : ℂ)) f)) :
    letI := T.topology
    (blockImage T D ρ' σ u Q').representation.Equiv (blockImage T D ρ σ u Q).representation :=
  subrepresentationEquivOfComm (permutedProductEquiv T σ u e) (blockLocalValue T D ρ' σ u Q')
    (blockLocalValue T D ρ σ u Q) (productEquiv T u e)
    (permutedProductEquiv_blockLocalValue T σ u Q' Q e hnat)

set_option maxHeartbeats 100000 in
theorem blockImageEquiv_descends (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (Q' : RationalFamily ρ' (permutedBlocks σ ρ') id (permutedParameter σ))
    (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    (e : ∀ i, letI := T.topology; (ρ' i).representation.Equiv (ρ i).representation)
    (hnat : ∀ f, letI := T.topology
      Q.value (fun j => (u j : ℂ))
          (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ)) f) =
        inducedBlockMap (B := permutedShape D σ) (π := permutedBlocks σ ρ')
          (π' := permutedBlocks σ ρ) (fun i => (e (σ⁻¹ i)).toIntertwiningMap)
          (permutedParameter σ (fun j => (u j : ℂ))) (Q'.value (fun j => (u j : ℂ)) f))
    (f : induced T D ρ' (fun j => (u j : ℂ))) :
    letI := T.topology
    (blockImageEquiv T σ u Q' Q e hnat).toLinearEquiv
        (blockImageQuot T D ρ' σ u Q' ((yEquiv T D ρ' u).symm.toLinearEquiv f)) =
      blockImageQuot T D ρ σ u Q ((yEquiv T D ρ u).symm.toLinearEquiv
        (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ)) f)) := by
  let := T.topology
  have h := subrepresentationEquivOfComm_rangeRestrict (permutedProductEquiv T σ u e)
    (blockLocalValue T D ρ' σ u Q') (blockLocalValue T D ρ σ u Q) (productEquiv T u e)
    (permutedProductEquiv_blockLocalValue T σ u Q' Q e hnat)
    ((yEquiv T D ρ' u).symm.toLinearEquiv f)
  have h₂ : productEquiv T u e ((yEquiv T D ρ' u).symm.toLinearEquiv f) =
      (yEquiv T D ρ u).symm.toLinearEquiv
        (inducedBlockMap (fun i => (e i).toIntertwiningMap) (fun j => (u j : ℂ)) f) := by
    simp only [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap]
    rw [productEquiv_apply, Representation.Equiv.apply_symm_apply]
  rw [h₂] at h
  exact h

/-- Two equivalences of the images agree when they agree on the images of the values. -/
theorem blockImage_equiv_ext (σ : Equiv.Perm (Fin D.length)) (u : Fin D.length → ℝ)
    (Q' : RationalFamily ρ' (permutedBlocks σ ρ') id (permutedParameter σ))
    (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    {b₁ b₂ : letI := T.topology
      (blockImage T D ρ' σ u Q').representation.Equiv (blockImage T D ρ σ u Q).representation}
    (h : ∀ f : induced T D ρ' (fun j => (u j : ℂ)),
      b₁.toLinearEquiv (blockImageQuot T D ρ' σ u Q' ((yEquiv T D ρ' u).symm.toLinearEquiv f)) =
        b₂.toLinearEquiv (blockImageQuot T D ρ' σ u Q' ((yEquiv T D ρ' u).symm.toLinearEquiv f))) :
    b₁ = b₂ := by
  let := T.topology
  apply Representation.Equiv.ext
  funext y
  obtain ⟨x, rfl⟩ := blockImageQuot_surjective T D ρ' σ u Q' y
  have hx : (yEquiv T D ρ' u).symm.toLinearEquiv ((yEquiv T D ρ' u) x) = x :=
    (yEquiv T D ρ' u).symm_apply_apply x
  have h' := h ((yEquiv T D ρ' u) x)
  rw [hx] at h'
  exact h'

end BlockImageEquiv

end Langlands.Endoscopy.TwistedGL
