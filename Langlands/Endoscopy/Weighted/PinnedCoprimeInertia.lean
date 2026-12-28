import Langlands.Endoscopy.Weighted.PinnedInertiaWeight
import Langlands.Endoscopy.Weighted.TorusInertiaNorm
import Langlands.Endoscopy.Weighted.PinnedGoodReduction

/-! # Pinned descent for stabilizers with coprime inertia -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open LocalGalois LocalGalois.Separable TorusIndex
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v e a b d s u l z a' b' i' j' k t r
set_option maxRecDepth 4096
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TorusIndex
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Order of the inertia image on geometric characters. -/
def inertiaOrder : ℕ :=
  (restriction (characterLattice.galoisRepresentation F (SeparableClosure F) T)
    (separableInertia F)).ker.index

theorem inertiaOrder_pos (hT : IsTorus T.toGrp) : 0 < inertiaOrder T := by
  obtain ⟨L,hL,hfix⟩ :=
    characterLattice.exists_finiteDimensional_galoisRepresentation_eq_self
      (K := SeparableClosure F) T hT
  have : Finite (Gal(SeparableClosure F/F) ⧸ L.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ L.fixingSubgroup_isOpen
  have : L.fixingSubgroup.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  let ρ := characterLattice.galoisRepresentation F (SeparableClosure F) T
  have h : L.fixingSubgroup.comap (separableInertia F).subtype ≤
      (restriction ρ (separableInertia F)).ker := by
    intro i hi
    exact MonoidHom.mem_ker.mpr (LinearMap.ext (hfix i.val hi))
  exact Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le h).index_ne_zero

theorem inertiaOrder_one (h : IsSplitTorus ((CommGroupScheme.baseChange
    (algebraBaseMap F (inertiaFixedField F))).obj T).toGrp) : inertiaOrder T = 1 := by
  apply Subgroup.index_eq_one.mpr
  apply top_unique
  intro i _
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  have hi : i.val ∈ (inertiaFixedField F).fixingSubgroup := by
    rw [fixingSubgroup_inertiaFixedField]
    exact i.property
  exact WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup T _ h hi

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem uniqueDiv (hT : IsTorus T.toGrp) :
    HasUniqueDiv (Ngo.Nonstandard.geometricCharacters T) := by
  have : Module.Free ℤ (Ngo.Nonstandard.geometricCharacters T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite
      (GaloisPinningData.isSplitTorus_separableClosure T hT)).1
  exact .of_isTorsionFree ℤ _

variable {T} {Z W : CommGroupScheme (Spec (CommRingCat.of F))}

theorem ProductIsogeny.coprime_order
    (f : ProductIsogeny (characterLattice.galoisRepresentation F (SeparableClosure F) T)
      (characterLattice.galoisRepresentation F (SeparableClosure F) Z)
      (characterLattice.galoisRepresentation F (SeparableClosure F) W))
    (hT : IsTorus T.toGrp) (hZ : IsTorus Z.toGrp) (hW : IsTorus W.toGrp)
    (hc : f.n.Coprime (inertiaOrder T)) (φ : Gal(SeparableClosure F/F)) :
    torsionOrder T φ = torsionOrder Z φ * torsionOrder W φ := by
  have := uniqueDiv T hT
  have := uniqueDiv Z hZ
  have := uniqueDiv W hW
  exact f.kernel_order (separableInertia F) φ (Nat.card 𝓀[F]) hc

end TorusIndex

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}

namespace PinnedStandardFamily
variable {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U p}
  {A : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j C}

theorem TwistTori.weight_one {y : Fin A.n} (B : A.TwistTori y)
    (hc : B.power.n.Coprime (inertiaOrder B.lower.torus)) : B.weight = 1 := by
  let D := A.position y
  let R := (D.shifted.geometry A.W.ω 1).chart B.c.1
  have : Smooth D.P.D.X.hom := D.Cv.isCover.isConnectedReductive.smooth
  obtain ⟨p₀,hp⟩ := D.torus.exists_projection coverLieProjection
  have hx := chart_point _ _ _ R.r R.Y hp R.lifts B.c.2
  let f := B.power.stabilizerIsogeny D.Cv.isCover hp B.lower B.upper _ hx
  have hf : f.n.Coprime (inertiaOrder B.lower.torus) := by
    change (B.power.n * B.power.n).Coprime _
    exact hc.mul_left hc
  obtain ⟨φ,hφ⟩ := SepClosed.absoluteResidueHom_surjective U.F (SeparableClosure U.F)
    (Galois.FiniteField.arithmeticFrobenius 𝓀[U.F])
  have h := f.coprime_order B.lower.maximal.1 B.red.torus B.upper.maximal.1 hf φ
  rw [torsionOrder_of_model B.red.centerTorus B.red.torus B.red.O B.red.reductive,
    one_mul] at h
  rw [B.weight_inertia hφ, TwistTori.inertiaWeight, h, div_self]
  exact Nat.cast_ne_zero.mpr (torsionOrder_pos _ B.upper.maximal.1 φ).ne'

theorem coefficient_of_coprime
    (h : ∀ y, ∃ B : A.TwistTori y, B.power.n.Coprime (inertiaOrder B.lower.torus)) :
    A.coefficient = 1 := by
  choose B hB using h
  have hn : (A.n : ℂ) ≠ 0 := by exact_mod_cast A.S.pos.ne'
  rw [A.coefficient_orders B]
  simp only [fun y => (B y).weight_one (hB y), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn]

end PinnedStandardFamily

namespace CompactRegular.PinnedExpansion.LocalComparison
open ValuativeRel
open private model_charP from Langlands.Endoscopy.Weighted.RegularCoverProof

variable {C : CompactRegular.{0,u,e,z,0,0,e,e,k,a,b,d,e,0} U
    (ringChar (LocalField.ResidueField U.F)) P}
  (B : PinnedExpansion.{v,e,a,b,d,s,u,e,z,0,0,e,e,k,t} C j)
  {N : ℕ} (M : LocalComparison.{e,a,b,d,u,z,k,r} (C := C) N)

/-- One coprimality test on a lower stabilizer per twist suffices, even
when the corresponding inertia image is nontrivial. -/
theorem identity_of_coprime_inertia
    (h2 : 2 < ringChar (LocalField.ResidueField U.F))
    (hg : WaldspurgerGood N (ringChar (LocalField.ResidueField U.F)))
    (H : WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,r})
    (hs : M.StandardSource) (hn : M.PairedSource)
    (hm : ∀ y, ∃ D : B.main.TwistTori y, D.power.n.Coprime (inertiaOrder D.lower.torus))
    (ha : ∀ n y, ∃ D : (B.lift n).family.TwistTori y,
      D.power.n.Coprime (inertiaOrder D.lower.torus)) :
    (P.sums j).endoscopic = (P.sums j).transferred := by
  let _ := model_charP U
  obtain ⟨h₁,h₂⟩ := M.lie h2 hg H hs hn
  exact B.identity hg.1 h₁ h₂ fun n =>
    (PinnedStandardFamily.coefficient_of_coprime (ha n)).trans
      (PinnedStandardFamily.coefficient_of_coprime hm).symm

end CompactRegular.PinnedExpansion.LocalComparison
end Unramified
end Langlands.Endoscopy.Weighted
