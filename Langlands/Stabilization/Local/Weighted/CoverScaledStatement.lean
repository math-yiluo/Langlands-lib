import Langlands.Stabilization.Local.Weighted.CoverRhoStatement
import Langlands.Stabilization.Local.Weighted.ScaledRho

/-! # Modified coefficients for a lifted root function -/

noncomputable section
open Classical Langlands.GMFamily
namespace Langlands.Stabilization.Local.Weighted
open ArthurRho
universe a e k m n g h v

/-- MW III.3.2, the variant of (1) for the scaled root systems of II.1.8. -/
def CoverScaledLaws : Prop :=
  ∀ {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (j : A →ₗ[ℝ] E) (R : Finset A) (T : Finset E) (B : A → ℚ) (C : E → ℚ)
    (a : Submodule ℝ A) (c : Submodule ℝ E) (i : a →ₗ[ℝ] c)
    (b : Submodule ℝ a) (d : Submodule ℝ c) (l : b →ₗ[ℝ] d),
    Function.Injective j → T = R.image j → (∀ x ∈ R, C (j x) = B x) →
    Function.Injective i → (∀ x, i (restrictedRoot a x) = restrictedRoot c (j x)) →
    Function.Injective l → (∀ y, l (restrictedRoot b y) = restrictedRoot d (i y)) →
    let S := restrictedB R B a
    let U := restrictedB T C c
    scaledRoots T C = (scaledRoots R B).image j ∧ U = S.image i ∧
    (restrictedRoots d U).erase 0 = ((restrictedRoots b S).erase 0).image l ∧
    (∀ β, multipleRootsB T C c (i β) = (multipleRootsB R B a β).image j ∧
      ordinaryRootsAt T C c (i β) = (ordinaryRootsAt R B a β).image i ∧
      rationalRay (ordinaryRootsAt T C c (i β)) (i β) =
        (rationalRay (ordinaryRootsAt R B a β) β).image i) ∧
    ∀ {K : Type k} [NontriviallyNormedField K] {M : Type m} [Group M] {N : Type n} [Group N]
      {G : S → Type g} [∀ β, Group (G β)] {H : U → Type h} [∀ β, Group (H β)]
      {V : c → c → Type v} [∀ β γ, NormedAddCommGroup (V β γ)] [∀ β γ, NormedSpace K (V β γ)]
      (X : ∀ β : S, SplitRhoModel K M (G β) (ordinaryRootsAt R B a β.val)
        (fun γ => V (i β.val) (i γ.val)))
      (Y : ∀ δ : U, SplitRhoModel K N (H δ) (ordinaryRootsAt T C c δ.val)
        (fun γ => V δ.val γ.val)) (u : M) (w : N),
      (∀ β (hβ : β ∈ S) (hδ : i β ∈ U),
        let D := X ⟨β,hβ⟩
        let Z := Y ⟨i β,hδ⟩
        RootCovers (V := V (i β)) i D.incl.range Z.incl.range
          (ordinaryRootsAt R B a β) (ordinaryRootsAt T C c (i β)) D.U Z.U D.tests Z.tests
          (D.incl.rangeRestrict u) (Z.incl.rangeRestrict w)) →
      (∀ β, i (scaledLeading R B a X u β) = scaledLeading T C c Y w (i β)) ∧
      (∀ β, i (scaledRhoSplit R B a X u β) = scaledRhoSplit T C c Y w (i β)) ∧
      ∀ α, l (scaledRho R B a X u b α) = scaledRho T C c Y w d (l α)

#check Langlands.Stabilization.Local.Weighted.CoverScaledLaws
end Langlands.Stabilization.Local.Weighted
