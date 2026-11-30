import Langlands.BaseChange.TwistedLeviJacquetDevissage
import Langlands.LocalField.FiniteExtension

/-!
# Relative twisted Jacquet trace realization from single-factor realization

For a cyclic extension `E/F` of a characteristic-zero nonarchimedean local field with the
entrywise automorphism `σ`, `TwistedLeviJacquetTraceRealizationReductionStatement` is the
implication from Rogawski (1988), Proposition 7.1, for a standard block parabolic of a single
`GL_n(E)` (`TwistedJacquetTraceRealizationStatement`, irreducible admissible σ-pairs) to its
relative form on the Levi products of `GL_n(E)` (`TwistedLeviJacquetTraceRealizationStatement`,
admissible finite-length σ-pairs). The theorem `twistedLeviJacquetTraceRealizationReduction`
proves the implication; it does not prove the hypothesis. See the paired Markdown.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric MeasureTheory HarmonicAnalysis
open scoped NNReal

universe u v z

/-- Twisted Jacquet trace realization on one general linear group implies its relative form on
Levi products. With field universe `u'`, extension universe `v'` and carrier universe `z'`,
`TwistedJacquetTraceRealizationStatement.{u', v', z'}` (one lift `φ` on `GL_n(E)` of each test
`f` on a standard block Levi, with the twisted trace of every irreducible admissible σ-pair at
`φ` equal to that of its unnormalized Jacquet module with the descended intertwiner at `f`)
implies `TwistedLeviJacquetTraceRealizationStatement.{u', v', z'}` (the same for a Levi product
`M_B` of `GL_n(E)` and the relative unnormalized Jacquet module along a refinement `C` of `B`,
for every admissible finite-length σ-pair, together with admissibility and finite length of the
relative Jacquet module). This is the passage from Rogawski (1988), Proposition 7.1, for
`GL_n(E)` to the same proposition for the Levi subgroups `M_B`. -/
def TwistedLeviJacquetTraceRealizationReductionStatement.{u', v', z'} : Prop :=
  TwistedJacquetTraceRealizationStatement.{u', v', z'} →
    TwistedLeviJacquetTraceRealizationStatement.{u', v', z'}

section SelfJacquet

variable {E : Type v} [Field E] {n : ℕ} (B : BlockShape n)
  (hBB : B.parabolic E ≤ B.parabolic E)

private theorem relProjection_self_apply (g : relParabolic E B B) :
    relProjection E B B g = g.val := by
  rw [relProjection_apply, show relEmbedding E B B g = B.leviInParabolic E g.val
    from Subtype.ext rfl, B.leviProjection_section]

private def relJacquetSelfEquiv {W : Type z} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (B.Levi E) W) : ρ.Equiv (relJacquet hBB ρ) := by
  let P := relParabolic E B B
  let N := (relProjection E B B).ker
  have hN (g : N) : g.val.val = 1 :=
    (relProjection_self_apply B g.val).symm.trans g.property
  let inv := Jacquet.lift (ρ.comp P.subtype) N (LinearMap.id : W →ₗ[ℂ] W) fun g => by
    apply LinearMap.ext
    intro x
    change ρ g.val.val x = x
    rw [hN g, map_one]
    rfl
  have hInv : Function.LeftInverse inv (relJacquetMk B ρ) := fun _ => rfl
  refine Representation.Equiv.mk
    (LinearEquiv.ofBijective (relJacquetMk B ρ)
      ⟨hInv.injective, Jacquet.mk_surjective (ρ.comp P.subtype) N⟩) ?_
  intro m
  apply LinearMap.ext
  intro x
  change relJacquetMk B ρ (ρ m x) = relJacquet hBB ρ m (relJacquetMk B ρ x)
  have hSection : (relLeviSection hBB m).val = m :=
    B.leviEmbedding_injective E (relLeviSection_embedding hBB m)
  rw [relJacquet_mk, hSection]

end SelfJacquet

section LocalField

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (σ : E ≃ₐ[F] E) {n : ℕ}

private local instance (m : ℕ) : T2Space (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_t2Space E m
private local instance (m : ℕ) : LocallyCompactSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace E m
private local instance (m : ℕ) : TotallyDisconnectedSpace (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
private local instance (m : ℕ) : SecondCountableTopology (GeneralLinear m E) :=
  LocalFieldTopology.generalLinear_secondCountableTopology E m
private local instance (m : ℕ) (D : BlockShape m) : MeasurableSpace (D.Levi E) := borel _
private local instance (m : ℕ) (D : BlockShape m) : BorelSpace (D.Levi E) := ⟨rfl⟩

private theorem exists_lift_self (B : BlockShape n) (hBB : B.parabolic E ≤ B.parabolic E)
    (μ ν : Measure (B.Levi E)) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (f : SchwartzBruhat (B.Levi E)) :
    ∃ φ, RealizesLeviJacquetTrace.{u,v,z} σ hBB μ ν f φ := by
  let r := ν.haarScalarFactor μ
  refine ⟨((r : ℝ) : ℂ) • f, ?_⟩
  intro W _ _ ρ hρ hfin A
  let e := relJacquetSelfEquiv B hBB ρ
  have hJ := isAdmissible_of_equiv e hρ
  have hJfin := FiniteLengthAssembly.finiteLength_of_injective
    e.symm.toIntertwiningMap e.symm.injective hfin
  refine ⟨hJ, hJfin, ?_⟩
  have hTrace := twistedDistribution_eq_of_equivariant μ ρ hρ _ hJ A.toLinearMap
    (relJacquetSigmaIntertwiner σ hBB A).toLinearMap e.toLinearEquiv
    (fun g w => e.toIntertwiningMap.isIntertwining _ _ g w) (fun _ => rfl)
  have hν : ν = r • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  rw [map_smul, twistedDistribution_eq_smul_of_measure μ ν hν, LinearMap.smul_apply, hTrace]

end LocalField

set_option maxHeartbeats 1200000 in
/-- Rogawski's single-GL trace realization implies the relative trace
realization for Levi products. -/
theorem twistedLeviJacquetTraceRealization_of_single
    (hSingle : TwistedJacquetTraceRealizationStatement.{u,v,z}) :
    TwistedLeviJacquetTraceRealizationStatement.{u,v,z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let : Module.Finite F E := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  intro B C hCB μ _ ν _ f
  by_cases hn : 0 < n
  · obtain ⟨S, hS⟩ := Aubert.exists_refinement_of_cuts_subset B C (cuts_subset_of_parabolic_le hCB)
    subst C
    obtain ⟨φ, hφ⟩ := exists_lift_of_irreducible σ B S hCB μ ν hSingle l hE hn f
    exact ⟨φ, realizesLeviJacquetTrace_of_irreducible σ B S hCB μ ν hφ⟩
  · have hn0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hCB' : C = B := BlockShape.cuts_injective
      (Finset.ext fun i => Fin.elim0 i)
    subst C
    exact exists_lift_self σ B hCB μ ν f

/-- Proof of `TwistedLeviJacquetTraceRealizationReductionStatement`: in positive rank the fine
block shape is the flattening of a refinement of the coarse one, factorwise lifts give a common
test on irreducible pairs by tensor decomposition and Haar rescaling, and socle dévissage extends
the identity to finite length; in rank zero the relative Jacquet quotient is the identity. -/
theorem twistedLeviJacquetTraceRealizationReduction.{u', v', z'} :
    TwistedLeviJacquetTraceRealizationReductionStatement.{u', v', z'} :=
  twistedLeviJacquetTraceRealization_of_single

end Langlands.BaseChange.TwistedLeviPaleyWiener
