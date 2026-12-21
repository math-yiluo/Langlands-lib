import Langlands.Endoscopy.Classification.LocalPlaneTransfer
import Langlands.LocalField.PadicBridge
import Langlands.Endoscopy.Classification.LocalBlockTwist
import Langlands.Endoscopy.Classification.LocalAubertRank
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Classification.LocalBoundaryProof
import Langlands.Endoscopy.Parameter.PadicNorm
import Langlands.Endoscopy.Classification.LocalAubertTrace

/-! # The Arthur plane for a local p-adic Weil group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Classification.PadicPlane
open Parameter Parameter.LocalKind Parameter.GlobalGL Packet Index PacketTable.AubertFamily
open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation Langlands.Weil.Local
open TwistedAubert Langlands.HarmonicAnalysis
open scoped PadicField.CanonicalLocalField
universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {B : PacketTable.{u,v,w,i,g,max (u+1) r,o} (W := localWeilGroup F) none}

/-- Rational charts, swaps and the ordinary Weil block comparisons in degrees
at most two. -/
structure Data (M : B.OrdinaryCatalog) where
  operators : B.Operators.{u,v,w,i,g,r,o,u} F.Carrier
  swap : ∀ x : Key (W := localWeilGroup F) none, x.G.degree ≤ 2 → x.G.CoTempered x.ψ → B.Swap x
  good : ∀ x : Key (W := localWeilGroup F) none, x.G.degree ≤ 2 → x.G.CoTempered x.ψ →
    ∀ j, (M.blocks (padicNorm F)).Tensor ((B.P x).block j)
  bad : ∀ x : Key (W := localWeilGroup F) none, x.G.degree ≤ 2 → x.G.CoTempered x.ψ →
    ∀ b ∈ (B.P x).bad, Nonempty (FiniteRepresentation.Equiv
      (matrixObject (diagonalWeil (M.rep (B.C.dualConj b)) (padicNorm F)))
      (dual (matrixObject (diagonalWeil (M.rep b) (padicNorm F)))))

variable {F} {M : B.OrdinaryCatalog} (A : Data F M)

def family : B.AubertFamily.{u,v,w,i,g,max (u+1) r,o,max u 1} 2 where
  R := (M.blocks (padicNorm F)).data
  J := B.duality A.operators.models
  source x h c := (M.blocks (padicNorm F)).row (A.swap x h c) (A.good x h c) (A.bad x h c)

variable {x : Key (W := localWeilGroup F) none}

/-- Realize the output labels on the sharp models. Compute the rank using
characters of a supporting Levi, including on a component constituent in
the full orthogonal case. -/
structure Realization (T : B.Operators.{u,v,w,i,g,r,o,u} F.Carrier)
    {R : InfinitesimalData.{u,v,w,max u 1} B.C} (X : B.AubertRow R x) (d : ℕ) where
  occurrences : X.swap.old.Occ ≃ (B.packet x).Occ
  iso : ∀ j, Nonempty ((B.Y.group (B.P x).group).model ((B.packet x).label (occurrences j)) ≅
    (T.models (B.P x).group).sharp (X.swap.old.label j))
  support : ∀ j, ∃ N, T.Supports (B.P x).group (X.swap.old.label j) N ∧
    Nonempty (Module.Basis (Fin (d / 2)) ℚ (ℚ ⊗[ℤ] GroupScheme.rationalCharacters N))
  full : ∀ h : B.C.kind (B.P x).group = .evenO, ∀ j,
    (T.full (B.P x).group h).Computes (X.swap.old.label j)

def Realization.comparison {T : B.Operators.{u,v,w,i,g,r,o,u} F.Carrier}
    {R : InfinitesimalData.{u,v,w,max u 1} B.C} {X : B.AubertRow R x} {d : ℕ}
    (H : Realization T X d) (hd : d ≤ 2) : X.PlaneComparison T.models d where
  occurrences := H.occurrences
  labels j := by
    let π := (B.packet x).label (H.occurrences j)
    refine Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans ?_)
    exact (SmoothRep.irreducibleIsoClass_eq_iff π.val.exists_eq.choose_spec.choose
      ((T.models (B.P x).group).irreducible _)).mpr (H.iso j)
  parity j := by
    obtain ⟨N, hN, ⟨b⟩⟩ := H.support j
    change T.rank _ _ % 2 = _
    rw [hN.rank_eq, GroupScheme.rationalCharacterRank, Module.finrank_eq_card_basis b,
      Fintype.card_fin]
    omega
  computes j := by
    unfold PacketTable.Operators.models
    split
    · exact H.full _ j
    · exact LocalGroup.RationalChart.atGroup_computes _ _ _ _

/-- A degree-one augmentation with a witness for the action on the quotient. -/
structure Augmentation (P : B.PrincipalData.{u,v,w,i,g,max (u+1) r,o,a} x) where
  C : TraceDiagram.{g,max (u+1) r} P.glGroup.X
  q : (C.ρ 1).IntertwiningMap (P.glGroup.model P.rep).representation
  resolves : C.Resolves 1 q
  twisted : ∀ z v, C.op 1 (C.ρ 1 z v) = C.ρ 1 (P.twist z) (C.op 1 v)
  witness : ∃ v, q v ≠ 0 ∧ q (C.op 1 v) = P.extension (q v)

def planeEuler {D : B.Transfers.{u,v,w,i,g,max (u+1) r,o,a}} (Z : Augmentation (D.gl x)) :
    Twisted D x := euler D x (ContinuousMulEquiv.refl _) Z.C 1

set_option maxHeartbeats 1500000 in
/-- Apply the degree induction and a normalized twisted resolution on the
same local family, with comparisons only at the rows of the two identities. -/
theorem application
    (L : LocalSystem.{u,v,w,i,g,max (u+1) r,o,a} (localWeilGroup F))
    (endpoint : ∀ H, (L.table none).index H = splitEven 0 →
      Nonempty (((L.table none).Y.group H).X ≃* (Fin 0 → F.Carrier) ≃ₗ[F.Carrier] (Fin 0 → F.Carrier)))
    (R : (L.table none).OrdinaryCatalog) (Y : Data F R)
    (C : Comparisons (localWeilGroup F)) (hb : (L.row.claims C).Below (oddSO 1))
    (hearly : L.row.Early C (oddSO 1)) :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    let D := L.transfer none
    let U := family Y
    ∃ (c : x.G.CoTempered x.ψ) (cl : Closed (n := 2) D x),
      ∀ Z : Augmentation (D.gl x),
      Realization Y.operators (U.source x le_rfl c) 2 →
      (∀ s, Realization Y.operators
        (U.source (D.choice x s).pos.key (cl s).1.1 (cl s).1.2) (if s = 0 then 2 else 0)) →
      (∀ s, Realization Y.operators
        (U.source (D.choice x s).neg.key (cl s).2.1 (cl s).2.2) (if s = 0 then 0 else 2)) →
      U.PrincipalTranspose D x le_rfl c (planeEuler (D := D) Z) →
      U.EndoscopicTranspose D x le_rfl c cl →
      L.row.Character x.G x.ψ ∧ L.PointCharacter x.G x.ψ ∧
      L.ArthurTrace ∧ ((L.table none).packet x).MultiplicityFree ∧
      (U.source x le_rfl c).Prescribed U.J ∧
      ∀ f, (D.L x).extendedTheta f = -planeEuler (D := D) Z f := by
  have he : (L.table none).TrivialEndpoint := by
    intro H hH
    obtain ⟨α⟩ := endpoint H hH
    exact ⟨fun x y => α.injective (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩
  have htw := (localFactors.{u,v,w,i,g,max (u+1) r,o,a} (L.table none)).1 R.weilTwists
  let G : Index (Quadratic (localWeilGroup F)) := oddSO 1
  let x := G.key (plane _ true)
  let D := L.transfer none
  have c : x.G.CoTempered x.ψ := arthur_coTempered _
  have cl : Closed (n := 2) D x := by
    intro s
    obtain ⟨hdim, _, good⟩ := (localFactors (L.table none)).2.2 D x s
    obtain ⟨hp, hm⟩ := good (L.presents none) htw c
    have hd : x.G.degree = 2 := rfl
    rw [hd] at hdim
    exact ⟨⟨hdim ▸ Nat.le_add_right _ _, hp⟩, ⟨hdim ▸ Nat.le_add_left _ _, hm⟩⟩
  have htemp := ((L.row.boundary C G).2.2 hb hearly).2.2.2.2
  refine ⟨c, cl, ?_⟩
  intro Z hmain hpos hneg hpr hen
  let T := planeEuler (D := D) Z
  have hn : (family Y).Normalized D x T := by
    have hβ := (L.arthurSigns ((family Y).source x le_rfl c) (family Y).J).2.1
    refine normalized_euler (family Y) D x (ContinuousMulEquiv.refl _) Z.C 1 Z.q
      Z.resolves (D.gl x).twist (fun _ => rfl) Z.twisted ?_
    obtain ⟨v, hv, hw⟩ := Z.witness
    refine ⟨v, hv, ?_⟩
    rw [hβ, pow_one, neg_mul_neg, one_mul, one_smul]
    exact hw
  have conv (ψ : G.Param) : L.row.Character G ψ ↔ L.PointCharacter G ψ := by
    have h := (localIndex he).2.2.2 D (G.key ψ)
    exact and_congr Iff.rfl (and_congr h.1.symm h.2.1.symm)
  obtain ⟨hold, _, hbij, _⟩ := htemp G le_rfl _ (deligne_tempered _)
  have hfree : ((L.table none).packet (G.key (plane _ false))).MultiplicityFree :=
    fun _ _ e => hbij.1 (Subtype.ext e)
  have A : (family Y).PlaneRows D x le_rfl c cl Y.operators.models :=
    ⟨rfl, hmain.comparison le_rfl, fun s => (hpos s).comparison (by split <;> decide),
      fun s => (hneg s).comparison (by split <;> decide)⟩
  obtain ⟨hp, hm, hc, htrace, hs⟩ := L.plane_of_rows he (family Y) c cl _ T A
    ((conv _).mp hold) hfree hn hpr hen
  exact ⟨(conv _).mpr hc, hc, htrace, hm, hp, hs⟩

end Langlands.Endoscopy.Classification.PadicPlane
