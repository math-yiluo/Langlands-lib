import Langlands.Analysis.OperatorTraceProof
import Langlands.Endoscopy.Real.CorrectedPacketLiftStatement
import Langlands.Endoscopy.Real.EvenLabelsStatement
import Langlands.Endoscopy.Real.RefinedIrreducibleLabelStatement

/-! # From a disconnected packet fibre to the even orthogonal outer sum -/

noncomputable section

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open Packet Multiplicative

universe u v w s t d i j

/-- Representatives above a single connected member, paired with finite-dimensional
refined labels. The label spaces can be taken in the universe of `ℂ`. -/
structure RefinedFibre {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] (φ : A →* MulAut G) (D : Type d) [Group D] where
  Index : Type j
  V : Index → Type
  [add : ∀ l, AddCommGroup (V l)]
  [module : ∀ l, Module ℂ (V l)]
  [finite : ∀ l, FiniteDimensional ℂ (V l)]
  label : ∀ l, Representation ℂ D (V l)
  rep : Index → HilbertRepresentation.{max u v,s} (G ⋊[φ] A)

attribute [instance] RefinedFibre.add RefinedFibre.module RefinedFibre.finite

namespace RefinedFibre

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
  {D : Type d} [Group D] {C : Type t} [CommGroup C]
  (B : RefinedFibre.{u,v,s,d,j} φ D) (p : D →* C) (q : C →* A)
  (η : q.ker →* ℂˣ) (π : HilbertRepresentation.{u,w} G)

/-- The uncorrected containment bijection on representatives. Equivariance is
written using the dual trace at the inverse, i.e. the original character. -/
def IsCorrespondence : Prop :=
  (∀ l, (B.rep l).IsIrreducible ∧ (B.rep l).IsUnitary ∧
    ∃ f : π.Space →ₗᵢ[ℂ] (B.rep l).Space,
      ∀ g x, f (π.action g x) = (B.rep l).action (inl g) (f x)) ∧
  (∀ l, (B.label l).IsIrreducible ∧ ContainsKernelLabel p q η (B.label l)) ∧
  (∀ l k, (B.rep l).IsEquivalent (B.rep k) → l = k) ∧
  (∀ l k, Nonempty (Representation.Equiv (B.label l) (B.label k)) → l = k) ∧
  (∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L : Representation ℂ D V), L.IsIrreducible → ContainsKernelLabel p q η L →
    ∃ l, Nonempty (Representation.Equiv (B.label l) L)) ∧
  ∀ l k (χ : A →* ℂˣ),
    (∀ r, (B.label k).dual.character r⁻¹ =
      (χ (q (p r)) : ℂ) * (B.label l).dual.character r⁻¹) →
    ∃ e : (B.rep l).Space ≃L[ℂ] (B.rep k).Space,
      ∀ g x, (B.rep k).action g (e x) = (χ g.right : ℂ) • e ((B.rep l).action g x)

/-- All irreducible labels in the fibre are accounted for by scalar extensions,
with their character values and their component twists. -/
theorem index (hirr : RefinedIrreducibleLabelStatement.{d,t,v,0})
    (hdesc : RefinedComponentDescentStatement.{d,t,v}) (hp : Function.Surjective p)
    (h : B.IsCorrespondence p q η π) :
    ∃ e : ComponentExtension (q.comp p) (η.comp (componentKernelMap p q)) ≃ B.Index,
      (∀ ρ r, (B.label (e ρ)).dual.character r⁻¹ = (ρ.val r : ℂ)) ∧
      IsSeparatedPacketLift π (fun ρ => B.rep (e ρ)) := by
  obtain ⟨hrep, hlab, hrinj, hlinj, hcov, htw⟩ := h
  choose f hf using fun l => ((hirr p hp q η (B.label l)).1.mp (hlab l)).exists
  have hfi : Function.Injective f := by
    intro l k he
    apply hlinj
    obtain ⟨a⟩ := hf l
    obtain ⟨b⟩ := hf k
    rw [he] at a
    exact ⟨a.trans b.symm⟩
  have hfs : Function.Surjective f := by
    intro ρ
    let L := Langlands.characterRepresentation (ρ.val.comp p)
    obtain ⟨hi, hc, _⟩ := (hirr p hp q η L).2 ρ ⟨.refl L⟩
    obtain ⟨l, hl⟩ := hcov L hi hc
    exact ⟨l, ((hirr p hp q η (B.label l)).1.mp (hlab l)).unique (hf l) hl⟩
  let e := (Equiv.ofBijective f ⟨hfi, hfs⟩).trans
    (Equiv.ofBijective _ ((hdesc p hp q).2 η).1)
  have hval : ∀ l r, (B.label l).dual.character r⁻¹ = ((e l).val r : ℂ) :=
    fun l => ((hirr p hp q η (B.label l)).2 _ (hf l)).2.2
  have hval' : ∀ ρ r, (B.label (e.symm ρ)).dual.character r⁻¹ = (ρ.val r : ℂ) := by
    intro ρ r
    rw [hval, e.apply_symm_apply]
  refine ⟨e.symm, hval', fun ρ => ⟨(hrep _).1, (hrep _).2.1⟩,
    fun ρ => (hrep _).2.2, fun ρ σ he => e.symm.injective (hrinj _ _ he), ?_⟩
  intro ρ χ
  apply htw _ _ χ
  intro r
  rw [hval', hval']
  rfl

end RefinedFibre

section

local notation "Δ" => Multiplicative (ZMod 2)

variable {G : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Δ]
  {φ : Δ →* MulAut G} {D : Type d} [Group D]
  {ι : Type t} [Fintype ι] (F : GoodFamily ι) (hz : F.det (z ι) = 0)
  (p : D →* Multiplicative (F.OEven hz)) (ε : Δ →* ℂˣ)
  (P : PairedPacket.{_,t,i} (HilbertRepresentation.{u,w} G) (F.SOEven hz))
  (B : P.Occ → RefinedFibre.{u,0,s,d,j} φ D)
  (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (r : D)

/-- The corrected sum on the stable occurrences, using the dual trace of a
refined label at the inverse and twisting the Hilbert action by `ε`. -/
def HasRefinedCosetSum (z : ℂ) : Prop :=
  let a := (evenProjection F hz (p r))⁻¹
  ∃ (S : Finset P.Occ) (b : P.Occ → ℂ),
    (∀ k, k ∈ S ↔ ∃ U : (P.label k).Space ≃ₗᵢ[ℂ] (P.label k).Space,
      ∀ g x, U ((P.label k).action g x) = (P.label k).action (φ a g) (U x)) ∧
    (∀ k ∈ S, ∃ l : (B k).Index,
      HasTwistedTraceOn (((B k).rep l).action.comp inl) H μ f
        (((B k).label l).dual.character r⁻¹ • ((ε a : ℂ) • ((B k).rep l).action (inr a))) (b k)) ∧
    z = ∑ k ∈ S, b k

omit [TopologicalSpace Δ] in
open Langlands.Analysis.OperatorIdeals in
/-- Scaling the right-hand operator scales the integrated twisted trace. -/
theorem twistedTrace_scale {V : Type s} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {π : G →* (V →L[ℂ] V)} {T : V →L[ℂ] V} {z : ℂ}
    (h : HasTwistedTraceOn π H μ f T z) (c : ℂ) :
    HasTwistedTraceOn π H μ f (c • T) (c * z) := by
  obtain ⟨L, hL, rfl, hInt⟩ := h
  refine ⟨c • L, isTraceClass_smul c L hL, operatorTrace_smul c L hL, fun x => ?_⟩
  simpa only [map_smul, smul_apply] using hInt (c • x)

/-- The effect of changing the correction, without changing any of the labels. -/
theorem HasRefinedCosetSum.twist (χ : Δ →* ℂˣ) {z : ℂ}
    (h : HasRefinedCosetSum F hz p ε P B H μ f r z) :
    HasRefinedCosetSum F hz p (χ * ε) P B H μ f r
      ((χ (evenProjection F hz (p r))⁻¹ : ℂ) * z) := by
  let a := (evenProjection F hz (p r))⁻¹
  obtain ⟨S, b, hS, hb, rfl⟩ := h
  refine ⟨S, fun k => (χ a : ℂ) * b k, hS, ?_, Finset.mul_sum ..⟩
  intro k hk
  obtain ⟨l, hl⟩ := hb k hk
  refine ⟨l, ?_⟩
  rw [MonoidHom.mul_apply, Units.val_mul, mul_smul, smul_comm _ (χ a : ℂ)]
  exact twistedTrace_scale H μ f hl _

/-- The full weighted sum on arbitrary extensions of the connected actions.
The pairing extends the connected packet pairing. The sign twists only the
Hilbert representative paired with the unmodified refined label. -/
def HasEvenExtensionSum (z : ℂ) : Prop :=
  let Ext := ∀ k, (G ⋊[φ] Δ) →* ((P.label k).Space →L[ℂ] (P.label k).Space)
  (∃ T : Ext, ∀ k, (T k).comp inl = (P.label k).action) ∧
  ∀ T : Ext, (∀ k, (T k).comp inl = (P.label k).action) →
    ∃ (τ : ∀ k, EvenLabel F hz (P.pairing k)) (c : P.Occ → ℂ),
      (∀ k, (∃ (l : (B k).Index) (e : (P.label k).Space ≃L[ℂ] ((B k).rep l).Space),
        (∀ x, ((B k).label l).dual.character x⁻¹ = (τ k).val (p x).toAdd) ∧
        ∀ g x, e (T k g x) = (ε g.right : ℂ) • ((B k).rep l).action g (e x)) ∧
        HasTwistedTraceOn (P.label k).action H μ f
          (T k (inr (evenProjection F hz (p r))⁻¹)) (c k)) ∧
      z = ∑ k, (τ k).val (p r).toAdd * c k

end

local notation "Δ" => Multiplicative (ZMod 2)

/-- For an even orthogonal occurrence family with an odd-dimensional block,
compare the corrected refined sum with the weighted sum over all occurrences.
The comparison uses a single identification of the connected component group. -/
def EvenOuterPacketStatement : Prop :=
  ∀ {ι : Type t} [Fintype ι] (F : GoodFamily ι) (hz : F.det (z ι) = 0),
    (∃ b, Odd (F.dim b)) →
    ∃ κ : Multiplicative (F.SOEven hz) ≃* (evenProjection F hz).ker,
      (∀ x, (κ (ofAdd x)).val = ofAdd (F.evenMap hz x)) ∧
      ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [TopologicalSpace Δ] [DiscreteTopology Δ] (φ : Δ →* MulAut G),
        Continuous (φ (ofAdd 1) : G → G) →
        ∀ {D : Type d} [Group D] [Finite D] (p : D →* Multiplicative (F.OEven hz)),
        Function.Surjective p → ∀ (ε : Δ →* ℂˣ)
          (P : PairedPacket.{_,t,i} (HilbertRepresentation.{u,w} G) (F.SOEven hz))
          (B : P.Occ → RefinedFibre.{u,0,s,d,j} φ D),
          (∀ k, (P.label k).IsIrreducible ∧ (P.label k).IsUnitary ∧
            (B k).IsCorrespondence p (evenProjection F hz)
              ((P.pairing k).toMonoidHom.toHomUnits.comp κ.symm.toMonoidHom) (P.label k)) →
          ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
            (r : D), (evenProjection F hz (p r))⁻¹ = ofAdd 1 →
            (∀ k, ∃ c, HasTraceOn (P.label k).action H μ f c) →
            (∃! z, HasRefinedCosetSum F hz p ε P B H μ f r z) ∧
            ∀ z, HasRefinedCosetSum F hz p ε P B H μ f r z ↔
              HasEvenExtensionSum F hz p ε P B H μ f r z

end Langlands.Endoscopy.Real
