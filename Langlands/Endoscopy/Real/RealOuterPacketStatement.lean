import Langlands.Endoscopy.Real.OrthogonalBlockExistenceStatement
import Langlands.Endoscopy.Real.OrthogonalBlockQuotientStatement
import Langlands.Endoscopy.Real.EvenOuterPacketStatement

/-! # The outer sum for real Weil sections with finite dual centralizer -/

noncomputable section

open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean Packet Multiplicative

universe w s d i j

local notation "Δ" => Multiplicative (ZMod 2)

variable (m : ℕ) (d₀ : ℝˣ)

/-- The real orthogonal group in its given coordinates, as invertible matrices. -/
def realFullGL : full m d₀ →* Matrix.GeneralLinearGroup (Index m) ℝ :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Space m ℝ))).symm.toMonoidHom.comp
      (full m d₀).subtype

/-- The topology of the real matrix group. The special group inherits the
subspace topology by its definition as a subgroup. -/
scoped instance realFullTopology : TopologicalSpace (full m d₀) :=
  TopologicalSpace.induced (realFullGL m d₀) inferInstance

scoped instance realFullTopologicalGroup : IsTopologicalGroup (full m d₀) :=
  isTopologicalGroup_induced (realFullGL m d₀)

scoped instance componentTopology : TopologicalSpace Δ := ⊥
scoped instance componentDiscrete : DiscreteTopology Δ := ⟨rfl⟩

/-- The action on real points via conjugation in the full group. -/
def realOuterAction (σ : Δ ≃* ℤˣ) : Δ →* MulAut (special m d₀) :=
  (EvenOrthogonal.action m d₀).comp σ.toMonoidHom

theorem continuous_realOuterAction (σ : Δ ≃* ℤˣ) (a : Δ) :
    Continuous (realOuterAction m d₀ σ a : special m d₀ → special m d₀) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : special m d₀ =>
    component m d₀ (σ a) * g.val * (component m d₀ (σ a))⁻¹)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

variable {m d₀} {ρ : RealWeil →* full m (1 : ℂˣ)} {n : ℕ}

/-- The centralizer projections on the two sides of the determinant square,
in the coordinates of a given orthogonal decomposition. -/
structure RealPacketProjection (L : OrthogonalBlocks ρ (Fin n)) where
  hz : L.family.det (z (Fin n)) = 0
  σ : Δ ≃* ℤˣ
  p : fullParameterCentralizer ρ →* Multiplicative (L.family.OEven hz)
  p₀ : specialParameterCentralizer ρ →* Multiplicative (L.family.SOEven hz)
  κ : Multiplicative (L.family.SOEven hz) ≃* (evenProjection L.family hz).ker
  sign : σ (ofAdd 1) = -1
  onto : Function.Surjective p
  onto₀ : Function.Surjective p₀
  coords : ∀ g a, L.ActsBy g a → p g = ofAdd (L.family.centralRelations.mkQ a)
  has_coords : ∀ g, ∃! a, L.ActsBy g a
  inclusion : ∀ x, (κ (ofAdd x)).val = ofAdd (L.family.evenMap hz x)
  square : ∀ g, (κ (p₀ g)).val = p (includeSpecial ρ g)
  component : ∀ g, σ (evenProjection L.family hz (p g)) = parameterComponent ρ g

namespace RealPacketProjection

variable {L : OrthogonalBlocks ρ (Fin n)} (Q : RealPacketProjection L)

/-- Transport the connected packet pairing to the determinant kernel. -/
def connected (ξ : AddChar (L.family.SOEven Q.hz) ℂ) :
    (evenProjection L.family Q.hz).ker →* ℂˣ :=
  ξ.toMonoidHom.toHomUnits.comp Q.κ.symm.toMonoidHom

/-- Its pullback on the connected side evaluates through the special projection. -/
theorem connected_special (ξ : AddChar (L.family.SOEven Q.hz) ℂ)
    (g : specialParameterCentralizer ρ) :
    ∃ h : Q.p (includeSpecial ρ g) ∈ (evenProjection L.family Q.hz).ker,
      (Q.connected ξ ⟨Q.p (includeSpecial ρ g), h⟩ : ℂ) = ξ (Q.p₀ g).toAdd := by
  rw [← Q.square]
  refine ⟨(Q.κ (Q.p₀ g)).property, ?_⟩
  change ξ (Q.κ.symm (Q.κ (Q.p₀ g))).toAdd = _
  rw [Q.κ.symm_apply_apply]

/-- An element of the outer component gives the required inverse component
for the operator in the coset identity. -/
theorem outer {g : fullParameterCentralizer ρ} (hg : parameterComponent ρ g = -1) :
    (evenProjection L.family Q.hz (Q.p g))⁻¹ = ofAdd 1 := by
  apply Q.σ.injective
  rw [map_inv, Q.component, hg, Q.sign]
  simp

/-- Comparison for all finite refinements and all connected packets on the
real group with the prescribed containment correspondence. The refined
sum may use any lift of the same full pairing class. -/
def HasComparison (d₀ : ℝˣ) : Prop :=
  ∀ {D : Type d} [Group D] [Finite D] (b : D →* fullParameterCentralizer ρ),
    Function.Surjective b → ∀ (ε : Δ →* ℂˣ)
      (P : PairedPacket.{_,0,i} (HilbertRepresentation.{0,w} (special m d₀))
        (L.family.SOEven Q.hz))
      (B : P.Occ → RefinedFibre.{0,0,s,d,j} (realOuterAction m d₀ Q.σ) D),
      (∀ k, (P.label k).IsIrreducible ∧ (P.label k).IsUnitary ∧
        (B k).IsCorrespondence (Q.p.comp b) (evenProjection L.family Q.hz)
          (Q.connected (P.pairing k)) (P.label k)) →
      ∀ (H : Subgroup (special m d₀)) [MeasurableSpace H] [BorelSpace H]
        (μ : Measure H) (f : special m d₀ → ℂ) (r : D), parameterComponent ρ (b r) = -1 →
        (∀ k, ∃ c, HasTraceOn (P.label k).action H μ f c) →
        (∃! z, HasEvenExtensionSum L.family Q.hz (Q.p.comp b) ε P B H μ f r z) ∧
        ∀ r' : D, Q.p (b r') = Q.p (b r) →
        ∀ z, HasRefinedCosetSum L.family Q.hz (Q.p.comp b) ε P B H μ f r' z ↔
          HasEvenExtensionSum L.family Q.hz (Q.p.comp b) ε P B H μ f r z

end RealPacketProjection

/-- For a stable real Weil section satisfying the standard L-parameter tests,
with finite dual centralizer, the projected occurrence labels give the
corrected outer sum for the reflection action on the real group. -/
def RealOuterPacketStatement : Prop :=
  ∀ (m : ℕ) (d₀ : ℝˣ) (r : ℂ) (hr : r ^ 2 = algebraMap ℝ ℂ d₀.val)
    (φ : OrthogonalSection m (realDiscriminant d₀ r hr)),
    IsL (k := .archimedean) (W := RealWeil) φ.toGL →
    Finite φ.dualCentralizer → φ.Stable →
    Finite (fullParameterCentralizer φ.toFull) ∧
    (∃ g, parameterComponent φ.toFull g = -1) ∧
    ∃ (n : ℕ) (L : OrthogonalBlocks φ.toFull (Fin n)) (Q : RealPacketProjection L),
      (∃ k, Odd (L.dim k)) ∧ Q.HasComparison.{w,s,d,i,j} d₀

/-- Only the class in the packet quotient enters the weighted sum. -/
theorem evenExtensionSum_eq {G : Type} [Group G] [TopologicalSpace G]
    {α : Δ →* MulAut G} {D : Type d} [Group D]
    {ι : Type} [Fintype ι] {F : GoodFamily ι} {hz : F.det (z ι) = 0}
    {p : D →* Multiplicative (F.OEven hz)} {ε : Δ →* ℂˣ}
    {P : PairedPacket.{_,0,i} (HilbertRepresentation.{0,w} G) (F.SOEven hz)}
    {B : P.Occ → RefinedFibre.{0,0,s,d,j} α D}
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {f : G → ℂ}
    {r r' : D} {z : ℂ} (hr : p r' = p r) :
    HasEvenExtensionSum F hz p ε P B H μ f r' z ↔ HasEvenExtensionSum F hz p ε P B H μ f r z := by
  unfold HasEvenExtensionSum
  rw [hr]

/-- Assemble the comparison from the centralizer computations, the real
Weil semisimplicity criterion and the paired packet identity. -/
theorem RealOuterPacketStatement.of_blocks
    (hs : OrthogonalSectionStatement.{0}) (hc : CommutingSemisimplicityStatement.{0,0,0})
    (he : OrthogonalBlockExistenceStatement.{0}) (hb : OrthogonalBlockCentralizerStatement.{0,0})
    (hq : OrthogonalBlockQuotientStatement.{0,0}) (ho : EvenOuterPacketStatement.{0,w,s,0,d,i,j}) :
    RealOuterPacketStatement.{w,s,d,i,j} := by
  intro m d₀ r hr φ hφ hf ha
  obtain ⟨n, ⟨L⟩⟩ := (he.realWeil hs hc φ hφ).mp hf
  obtain ⟨_, _, hfin, _, heq, _⟩ := hb φ.toFull L
  have hodd := heq.mp (((hs m _).2 φ).2.2.2.mpr ha)
  obtain ⟨hz, σ, p, p₀, hσ, hp, hp₀, hcoord, hval, hsquare, hcomp, _⟩ := hq φ.toFull L
  obtain ⟨κ, hκ, hsum⟩ := ho L.family hz hodd
  have hsq (g) : (κ (p₀ g)).val = p (includeSpecial φ.toFull g) :=
    (hκ (p₀ g).toAdd).trans (hsquare g)
  let Q : RealPacketProjection L :=
    ⟨hz, σ, p, p₀, κ, hσ, hp, hp₀, hval, hcoord, hκ, hsq, hcomp⟩
  refine ⟨hfin, ?_, n, L, Q, hodd, ?_⟩
  · obtain ⟨a, ha⟩ := hodd
    obtain ⟨g, hg⟩ := hp (ofAdd (L.family.centralRelations.mkQ (e a)))
    refine ⟨g, ?_⟩
    rw [← hcomp, hg, ← hσ]
    apply congrArg σ
    change ofAdd (L.family.det (e a)) = ofAdd (1 : ZMod 2)
    simp [GoodFamily.det, dimParity, e, OrthogonalBlocks.family]
    obtain ⟨t, ht⟩ := ha
    rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  · intro D _ _ b hbs ε P B hB H _ _ μ f g hg ht
    have h := hsum (realOuterAction m d₀ σ)
      (continuous_realOuterAction m d₀ σ _) (p.comp b) (hp.comp hbs) ε P B hB H μ f
    obtain ⟨huniq, hiff⟩ := h g (Q.outer hg) ht
    refine ⟨(existsUnique_congr hiff).mp huniq, ?_⟩
    intro g' hg' z
    have hdet := Q.outer hg
    rw [← hg'] at hdet
    refine ((h g' hdet ht).2 z).trans ?_
    exact evenExtensionSum_eq (p := p.comp b) hg'

end Langlands.Endoscopy.Real
