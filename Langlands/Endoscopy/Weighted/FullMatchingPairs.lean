import Langlands.Endoscopy.Weighted.LeviMatchingFibre
import Langlands.Endoscopy.Weighted.TransportedTwistProof

/-! # The full set of rational matching pairs and its surviving part -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "𝔤" => Additive (lieKernel D.G Ω)
local notation "T₀" => Q.point.twist

/-- Extend the family of common representatives to every twist, with no
integrality condition on the extra Lie representatives or torsion points. -/
structure Full where
  vectors : D₀.index → Set 𝔤
  represents : RepresentsTwistedLieClasses Γ ι₀ (T₀).N B₀.parameter.Z₀ D₀.t vectors
  restrict : ∀ i : DiagramSurvivors (T₀) D₀.t, vectors i.val = Set.range (D₀.vector i)
  rational : ∀ i, B.conj (D₀.t i)⁻¹ (T₀).base ∈ twistedCoset B (ι₀).range (T₀).origin

def full (hw : WaldspurgerGroupBound F D.G) : D₀.Full := by
  apply Classical.choice
  obtain ⟨-, -, -, ⟨V, hV⟩, -⟩ := B₀.enumeration.2.2 D₀.t D₀.reps
  obtain ⟨Z, hZ, h⟩ := RepresentsTwistedLieClasses.replace («Γ» := Γ) (j := ι₀)
    (N := (T₀).N) (Z₀ := B₀.parameter.Z₀) (t := D₀.t) (S := V) hV D₀.vector
    fun i => (D₀.transport i).2.2.2.2
  exact ⟨Z, hZ, h, fun i => (transportedTwist F D.G D.redG D.M D.redM hw (T₀) _
    (D₀.reps.mem i)).1⟩

namespace Full
variable {D₀} (V : D₀.Full)

abbrev All := {q : D₀.index × 𝔤 // q.2 ∈ V.vectors q.1}

def survives (q : V.All) : Prop :=
  twistSurvives Γ B ⊤ (T₀).base (T₀).unit (D₀.t q.val.1)

def geometric (q : V.All) : X :=
  descentPoint B B₀.parameter.E.exp (T₀).base (D₀.t q.val.1) q.val.2

/-- Rationality holds also away from the support of the unit. -/
theorem lift (q : V.All) : ∃ x, C.coordinates.geometric x = V.geometric q := by
  have hz := V.represents.1 q.val.1 q.property
  have hv : q.val.2 ∈ B₀.parameter.E.domain := by
    obtain ⟨a, -, ha⟩ := hz.2
    rw [← smul_inv_smul (D₀.t q.val.1) q.val.2, ← ha]
    exact B₀.parameter.E.stable _ _ (B₀.parameter.E.stable _ _ B₀.parameter.domain)
  have hf : B₀.parameter.E.exp q.val.2 ∈ (ι₀).range := by
    rw [(HyperspecialMatching.rational_map D.redG).2]
    intro σ
    rw [B₀.parameter.E.galois σ _ hv, hz.1 σ]
  obtain ⟨u, hu⟩ := hf
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := V.rational q.val.1
  change B.left (ι₀ k) (T₀).origin = _ at hk
  refine ⟨P.L.P.left (M.f (u * k)) M.origin, ?_⟩
  rw [C.coordinates.left, M.geometric, M.integral, ← Q.point.origin, map_mul, B.mul_left, hk, hu]
  rfl

def point (q : V.All) : P.L.X := Classical.choose (V.lift q)

theorem geometric_point (q : V.All) : C.coordinates.geometric (V.point q) = V.geometric q :=
  Classical.choose_spec (V.lift q)

theorem incl_point (q : V.All) : P.L.incl (V.point q) = B₀.levi.point (V.geometric q) := by
  rw [← B₀.realization.point, V.geometric_point]

theorem mem (q : V.All) : P.L.incl (V.point q) ∈ P.locus j := by
  rw [V.incl_point]
  exact ((B₀.enumeration.2.2 D₀.t D₀.reps).2.2.2.2 V.vectors V.represents).2.1 q

theorem covers (x : P.L.X) (hx : P.L.incl x ∈ P.locus j) :
    ∃ q : V.All, P.L.P.IsConjugate ⊤ x (V.point q) := by
  obtain ⟨q, a, ha, he⟩ :=
    ((B₀.enumeration.2.2 D₀.t D₀.reps).2.2.2.2 V.vectors V.represents).2.2.1 _ hx
  refine ⟨q, ⟨a, ha⟩, Subgroup.mem_top _, P.L.injective ?_⟩
  rw [P.L.conj, V.incl_point]
  exact he

theorem support (q : V.All) {a : P.R.G} (ha : P.R.space.conj a (P.L.incl (V.point q)) ∈ P.R.coset) :
    V.survives q := by
  rw [V.incl_point] at ha
  exact ((B₀.enumeration.2.2 D₀.t D₀.reps).2.2.2.2 V.vectors V.represents).2.2.2.1 q a ha

theorem same_twist {q q' : V.All} (h : P.L.P.IsConjugate ⊤ (V.point q) (V.point q')) :
    q'.val.1 = q.val.1 := by
  obtain ⟨a, -, ha⟩ := h
  obtain ⟨g, rfl⟩ := M.f.surjective a
  apply (((B₀.enumeration.2.2 D₀.t D₀.reps).2.2.2.2 V.vectors V.represents).1.conj q q' _).1
  refine ⟨ι₀ g, ⟨g, rfl⟩, ?_⟩
  change B.conj (ι₀ g) (V.geometric q) = V.geometric q'
  rw [← V.geometric_point, ← V.geometric_point, ← ha, TwistedSpace.conj, TwistedSpace.conj,
    C.coordinates.right, C.coordinates.left, map_inv, M.geometric]

variable (J : D₀.Refined)

/-- The precise restriction of the full set of pairs, with the Lie
coordinate in the common ordinary quotient. -/
def restrictEquiv : D₀.Pairs ≃ {q : V.All // V.survives q} := by
  let e (p : D₀.Pairs) : {q : V.All // V.survives q} :=
    ⟨⟨(p.1.val, D₀.vector p.1 (J.ordinaryEquiv.symm p.2)), by
      change D₀.vector p.1 _ ∈ V.vectors p.1.val
      rw [V.restrict p.1]
      exact Set.mem_range_self _⟩, p.1.property⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨k, y⟩ he
    have hik : i = k := Subtype.ext (congrArg (fun q => q.val.val.1) he)
    subst k
    have hxy : x = y := J.ordinaryEquiv.symm.injective
      ((D₀.transport i).2.2.2.1 (congrArg (fun q => q.val.val.2) he))
    rw [hxy]
  · rintro ⟨⟨⟨i, x⟩, hx⟩, hi⟩
    let k : DiagramSurvivors (T₀) D₀.t := ⟨i, hi⟩
    have hx' : x ∈ V.vectors k.val := hx
    rw [V.restrict k] at hx'
    obtain ⟨v, hv⟩ := hx'
    refine ⟨(k, J.ordinaryEquiv v), Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
    exact (congrArg (D₀.vector k) (J.ordinaryEquiv.symm_apply_apply v)).trans hv

theorem point_restrict (p : D₀.Pairs) :
    V.point (V.restrictEquiv J p).val = J.leviPhi p := by
  apply P.L.injective
  rw [V.incl_point, J.incl_leviPhi]
  rfl

abbrev fibre (x : P.L.X) := {q : V.All // P.L.P.IsConjugate ⊤ x (V.point q)}

/-- A rational conjugacy fibre is either entirely retained or entirely
discarded. In particular the restriction does not change the size of a
fibre above an element of the image. -/
theorem survives_of_fibre {x : P.L.X} (q q' : V.fibre x) (h : V.survives q.val) :
    V.survives q'.val := by
  obtain ⟨a, -, ha⟩ := q.property
  obtain ⟨b, -, hb⟩ := q'.property
  have hc : P.L.P.IsConjugate ⊤ (V.point q.val) (V.point q'.val) := by
    refine ⟨a⁻¹ * b, Subgroup.mem_top _, ?_⟩
    rw [← ha, ← P.L.P.conj_mul, mul_inv_cancel_left, hb]
  unfold survives
  rw [V.same_twist hc]
  exact h

def fibreEquiv (x : P.L.X) (hx : Nonempty (J.leviFibre x)) : J.leviFibre x ≃ V.fibre x := by
  let e (p : J.leviFibre x) : V.fibre x :=
    ⟨(V.restrictEquiv J p.val).val, by rw [V.point_restrict]; exact p.property⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro p p' h
    have he := congrArg Subtype.val h
    exact Subtype.ext ((V.restrictEquiv J).injective (Subtype.ext he))
  · intro q
    obtain ⟨p⟩ := hx
    have hq := V.survives_of_fibre (e p) q (V.restrictEquiv J p.val).property
    obtain ⟨r, hr⟩ := (V.restrictEquiv J).surjective ⟨q.val, hq⟩
    have he : (V.restrictEquiv J r).val = q.val := congrArg Subtype.val hr
    refine ⟨⟨r, ?_⟩, Subtype.ext he⟩
    rw [← V.point_restrict J, he]
    exact q.property

theorem multiplicity (hm : DiagramRowModel C M j)
    (hγ : O.diagramLocus gamma = O.diagramLocus (C.target (P.L.q j.val))) (p : D₀.Pairs) :
    let x := J.leviPhi p
    let m := (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)
    let n := Nat.card (DiagramSurvivors (T₀) D₀.t)
    m ≠ 0 ∧ Nat.card (V.fibre x) * m = n ∧ Nat.card (V.fibre x) = n / m := by
  have h : Nonempty (J.leviFibre (J.leviPhi p)) :=
    ⟨p, 1, Subgroup.mem_top _, (P.L.P.centralizer _).one_mem⟩
  have count := J.levi_multiplicity_at hm hγ p
  dsimp only at count
  rw [Nat.card_congr (V.fibreEquiv J _ h)] at count
  exact count

end Full
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
