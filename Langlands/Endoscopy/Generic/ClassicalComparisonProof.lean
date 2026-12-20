import Langlands.Endoscopy.Generic.ClassicalComparison
import Langlands.Endoscopy.Generic.OuterExpansionProof
import Langlands.Endoscopy.Generic.ExternalTraceProof
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

/-! # The connected comparison from averaged product tests -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR ClassicalPacket Filter
universe u v w i g r o j b h z e a m p k l

private theorem averageValue {G : Type h} [Group G] [TopologicalSpace G] (c : G ≃ₜ* G)
    (f : SchwartzBruhat G) (x : G) :
    outerAverage c f x = (2 : ℂ)⁻¹ * (f x + f (c.symm x)) := rfl

private theorem expandAverage {G H : Type h} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (c : G ≃ₜ* G) (d : H ≃ₜ* H)
    (f : SchwartzBruhat (G × H)) {n : ℕ}
    (u : Fin n → SchwartzBruhat G) (v : Fin n → SchwartzBruhat H)
    (hf : ∀ x y, f (x,y) = ∑ a, u a x * v a y) (y : G × H) :
    outerAverage (productAut (.refl _) d) (outerAverage (productAut c (.refl _)) f) y =
      ∑ a, outerAverage c (u a) y.1 * outerAverage d (v a) y.2 := by
  rcases y with ⟨x,y⟩
  simp only [averageValue]
  change (2 : ℂ)⁻¹ * (2⁻¹ * (f (x,y) + f (c.symm x,y)) +
    2⁻¹ * (f (x,d.symm y) + f (c.symm x,d.symm y))) = _
  simp only [hf, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem secondCompatibility {G H : Type h} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {I : Type j} {Z : Type} [TopologicalSpace Z] {R : Type p}
    (A : Expansion.{h,j,0,p,l} (G × H) I Z R)
    (c : G ≃ₜ* G) (d : H ≃ₜ* H) (σ ρ : SchwartzBruhat Z →ₗ[ℂ] SchwartzBruhat Z)
    (hρ : OuterCompatible A (productAut (.refl _) d) ρ) :
    OuterCompatible (averagedExpansion A (productAut c (.refl _)) σ)
      (productAut (.refl _) d) ρ := by
  refine ⟨?_,hρ.2⟩
  intro x
  filter_upwards [hρ.1 x] with n hn
  dsimp only [averagedExpansion]
  rw [hn]
  ext ⟨y,z⟩
  rfl

section
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} {s : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s)
    (V : Coordinates D.pos D.pos.w₀) (W : Coordinates D.neg D.neg.w₀)

private theorem extendSum (f : SchwartzBruhat (D.pos.G × D.neg.G)) {n : ℕ}
    (u : Fin n → SchwartzBruhat D.pos.G) (v : Fin n → SchwartzBruhat D.neg.G)
    (hf : ∀ y, f y = ∑ a, u a y.1 * v a y.2) :
    productTest D V W f = ∑ a, S.tensor (V.lift (u a)) (W.lift (v a)) := by
  funext y
  rw [Finset.sum_apply]
  by_cases hp : S.inIdentity _ y.1
  · by_cases hn : S.inIdentity _ y.2
    · simp only [productTest, dite_eq_left hp, dite_eq_left hn, hf, Spectrum.tensor]
      apply Finset.sum_congr rfl
      intro b _
      have ev := V.eval (u b) (V.β.symm ⟨y.1,hp⟩)
      have ew := W.eval (v b) (W.β.symm ⟨y.2,hn⟩)
      rw [Equiv.apply_symm_apply] at ev ew
      exact congrArg₂ (· * ·) ev.symm ew.symm
    · simp only [productTest, dite_eq_left hp, dite_eq_right hn, Spectrum.tensor,
        (show ∀ b, (W.lift (v b)).val.val y.2 = 0 from fun b => (W.lift (v b)).property _ hn),
        mul_zero, Finset.sum_const_zero]
  · simp only [productTest, dite_eq_right hp, Spectrum.tensor,
      (show ∀ b, (V.lift (u b)).val.val y.1 = 0 from fun b => (V.lift (u b)).property _ hp),
      zero_mul, Finset.sum_const_zero]
end

/-- The comparison, given the averaging of expansions (used for the source
and for the target expansions) and the external trace identity. -/
theorem classicalComparison_of_inputs (avg : OuterExpansionStatement.{h,j,z,0,m,k})
    (avg' : OuterExpansionStatement.{h,j,z,0,p,l})
    (trace : ExternalTraceStatement.{h,h,z,z}) :
    ClassicalComparisonStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} := by
  intro F _ _ _ _ _ C S P X
  constructor
  · intro P' Y
    have ht := fun i j => admissibleExternalTensor X.G Y.G (X.Q.V i) (Y.Q.V j)
      (X.Q.π i) (Y.Q.π j) (X.Q.adm i) (Y.Q.adm j)
    exact ⟨⟨fun i j => (ht i j).1, fun i j => (ht i j).2 (X.Q.irr i) (Y.Q.irr j)⟩⟩
  intro w' s D U V W R _ plus minus T ι hi hj τ σ ρ hτ hσ hρ
  let c := productAut V.c (ContinuousMulEquiv.refl D.neg.G)
  let d := productAut (ContinuousMulEquiv.refl D.pos.G) W.c
  let A := averagedExpansion T.A U.c τ
  let B := averagedExpansion (averagedExpansion T.B c σ) d ρ
  let M := fun f f' => ∃ x y, averagedMatching D U V W x y ∧
    f = outerAverage U.c x ∧ f' = productAverage D V W y
  have hs := (avg _ _ _ _ _ T.source hτ).1
  have ht := (avg' _ _ _ _ _ T.target hσ).1
  have hu := (avg' _ _ _ _ _ ht (secondCompatibility T.B V.c W.c σ ρ hρ)).1
  have htrans : Transfers A B M T.L (fourierTransferFactor T.ψ T.β T.β') T.Δ := by
    refine ⟨T.transfer.1, ?_, T.transfer.2.2⟩
    intro x y hxy
    filter_upwards [T.transfer.2.1 x y hxy] with n hn
    exact ⟨_,_,hn,rfl,rfl⟩
  let T' : RegularTest X.μ (D.pos.μ.prod D.neg.μ) X.Q.characters
      (D.tensor.characters D.pos D.neg) M w'.U w'.χ
      (fun r => (plus r).U.prod (minus r).U)
      (fun r => prodCharacter (plus r).χ (minus r).χ) :=
    { T with A := A, B := B, source := hs, target := hu, transfer := htrans }
  refine ⟨⟨R, plus, minus, M, T', ι, hi, hj, ?_⟩⟩
  rintro _ _ ⟨x,y,hxy,rfl,rfl⟩
  obtain ⟨n,u,v,hy⟩ := SchwartzBruhat.exists_tensor_expansion y
  let u' := fun b => outerAverage V.c (u b)
  let v' := fun b => outerAverage W.c (v b)
  have he : ∀ z, productAverage D V W y z = ∑ b, u' b z.1 * v' b z.2 :=
    expandAverage V.c W.c y u v hy
  refine ⟨_,U.reads x,n,fun b => (V.lift (u' b), W.lift (v' b)), ?_,
    u',v',he,fun b => V.reads _,fun b => W.reads _,?_⟩
  · unfold averagedMatching at hxy
    rw [extendSum D V W _ u' v' he] at hxy
    exact hxy
  · intro z
    exact trace D.pos.μ D.neg.μ _ u' v' he _ _ _ _ _

/-- The connected comparison of `ClassicalComparisonStatement`. -/
theorem classicalComparison :
    ClassicalComparisonStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} :=
  classicalComparison_of_inputs outerExpansion outerExpansion externalTrace

end Langlands.Endoscopy.Generic
