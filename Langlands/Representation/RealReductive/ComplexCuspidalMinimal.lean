import Langlands.Representation.RealReductive.ComplexCuspidalMinimalStatement
import Langlands.Representation.RealReductive.CayleyRankOneCartan
import Langlands.Representation.RealReductive.CartanTraceForm

/-! # Minimality from the split part of a Cartan in a complex group -/

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

private theorem mem_of_commute_cartan {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra}
    (hx : ∀ Y ∈ h, Commute (X : A) (Y : A)) : X ∈ h := by
  rw [← hh.self_normalizing]
  refine (h.mem_normalizer_iff X).mpr fun Y hY => ?_
  have hz : ⁅X,Y⁆ = 0 := Subtype.ext (sub_eq_zero.mpr (hx Y hY).eq)
  exact hz.symm ▸ h.zero_mem

/-- The compact directions of a Cartan become split on multiplication by `I`.
Thus its split part alone suffices to test commutation. -/
theorem ParabolicPair.isMinimal_of_complex_isCuspidal (P : ParabolicPair R) [Algebra ℂ A]
    (hI : ∀ X ∈ R.lieAlgebra, Complex.I • X ∈ R.lieAlgebra)
    (hd : ∀ X : A, R.dagger (Complex.I • X) = -(Complex.I • R.dagger X))
    (hc : P.IsCuspidal) : P.IsMinimal := by
  obtain ⟨h, hh, hs⟩ := P.exists_thetaStableCartan_splitPart hc
  intro X hX hdX hcomm
  rw [hs] at hcomm ⊢
  refine ⟨⟨X, hX⟩, ⟨mem_of_commute_cartan hh.1 ?_, R.mem_pSpace.mpr hdX⟩, rfl⟩
  intro Y hY
  obtain ⟨K, H, hK, hH, he⟩ := exists_cartan_compact_add_split hh ⟨Y,hY⟩
  let k : A := ((K : R.lieAlgebra) : A)
  let ik : R.lieAlgebra := ⟨Complex.I • k, hI _ (K : R.lieAlgebra).property⟩
  have hik : ik ∈ h := mem_of_commute_cartan hh.1 fun Z hZ =>
    (R.commute_of_mem_cartan hh.1 K.property hZ).smul_left Complex.I
  have hdag : R.dagger k = -k := R.mem_realKAlgebra.mp hK
  have hip : ik ∈ R.pSpace := by
    rw [R.mem_pSpace]
    change R.dagger (Complex.I • k) = Complex.I • k
    rw [hd, hdag, smul_neg, neg_neg]
  have hi := hcomm (Complex.I • k) ⟨ik, ⟨hik, hip⟩, rfl⟩
  rw [smul_mul_assoc, mul_smul_comm] at hi
  have hk : Commute X k := (smul_right_injective A Complex.I_ne_zero hi).symm
  have ha : Commute X ((H : R.lieAlgebra) : A) :=
    (hcomm _ ⟨H, ⟨H.property, hH⟩, rfl⟩).symm
  have heq : k + ((H : R.lieAlgebra) : A) = (Y : A) :=
    congrArg (fun Z : h => ((Z : R.lieAlgebra) : A)) he
  rw [← heq]
  exact hk.add_right ha

theorem complexCuspidalMinimal : ComplexCuspidalMinimalStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R P _
  exact P.isMinimal_of_complex_isCuspidal

end Langlands.RealReductive
