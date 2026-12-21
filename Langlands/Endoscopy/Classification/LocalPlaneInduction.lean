import Langlands.Endoscopy.Classification.LocalPlaneRank
import Langlands.Endoscopy.Classification.LocalPlaneSides
import Langlands.Endoscopy.Classification.LocalPadicPlane

/-! # The p-adic ordinary plane from minimal parabolic constituents -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Classification.PadicPlane
open Parameter Packet Index PacketTable.AubertFamily GroupScheme
open Langlands.Weil.Local
open scoped PadicField.CanonicalLocalField
universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {B : PacketTable.{u,v,w,i,g,max (u+1) r,o} (W := localWeilGroup F) none}
    (T : B.Operators.{u,v,w,i,g,r,o,u} F.Carrier)
    {R : InfinitesimalData.{u,v,w,max u 1} B.C}
    {x : Key (W := localWeilGroup F) none} (X : B.AubertRow R x)

def Torus (D : LocalGroup.RationalChart F.Carrier) (n : ℕ) : Prop :=
  Nonempty (D.T.toGrp ≅ splitTorus (Spec (CommRingCat.of F.Carrier)) (ULift.{u} (Fin n)))

theorem Torus.rank {D : LocalGroup.RationalChart F.Carrier} {n : ℕ} (h : Torus D n) :
    splitTorusRank D.T = n := by
  obtain ⟨e⟩ := h
  rw [splitTorusRank_eq_card_of_splitting e]
  simp [Nat.card_eq_fintype_card]

/-- Identify the occurrences by constituents of the minimal parabolic term
on the main row. -/
structure InducedPacket where
  connected : B.C.kind (B.P x).group ≠ .evenO
  torus : Torus (T.chart (B.P x).group connected) 1
  occurrences : X.swap.old.Occ ≃ (B.packet x).Occ
  other : ∀ j, (T.chart (B.P x).group connected).OtherConstituent
    (T.equiv (B.P x).group connected) (X.swap.old.label j) ((B.packet x).label (occurrences j))

private def realize (h : B.C.kind (B.P x).group ≠ .evenO) (d : ℕ) (hd : d ≤ 2)
    (f : X.swap.old.Occ ≃ (B.packet x).Occ)
    (hπ : ∀ j, (T.chart (B.P x).group h).PlaneConstituent
      (T.equiv (B.P x).group h) (X.swap.old.label j) ((B.packet x).label (f j)) d) :
    Realization T X d := by
  let G := (B.P x).group
  let D := T.chart G h
  have hall (j) := D.planeConstituent_dual (T.equiv G h) (B.Y.connected G h)
    (X.swap.old.label j) ((B.packet x).label (f j)) hd (hπ j)
  refine ⟨f, fun j => ?_, fun j => ?_, fun he => (h he).elim⟩
  · let π := X.swap.old.label j
    let σ := (B.packet x).label (f j)
    have he : (T.models G).dual π = σ := by
      unfold PacketTable.Operators.models
      rw [dite_eq_right h]
      exact (hall j).2.1
    apply (SmoothRep.irreducibleIsoClass_eq_iff σ.val.exists_eq.choose_spec.choose
      ((T.models G).irreducible π)).mp
    exact σ.val.exists_eq.choose_spec.choose_spec.trans (congrArg Subtype.val he.symm)
  · have hs : T.Supports G (X.swap.old.label j) (D.standardLevi ∅) :=
      .connected h ∅ (hall j).1
    refine ⟨_, hs, ?_⟩
    let := hs.reductive.finite_rationalCharactersRat
    have hr : rationalCharacterRank (D.standardLevi ∅) = d / 2 := by
      rw [← hs.rank_eq]
      unfold PacketTable.Operators.rank PacketTable.Operators.models
      rw [dite_eq_right h]
      exact (hall j).2.2
    exact ⟨Module.finBasisOfFinrankEq ℚ _ hr⟩

def InducedPacket.realization {T : B.Operators.{u,v,w,i,g,r,o,u} F.Carrier}
    {X : B.AubertRow R x} (H : InducedPacket T X) : Realization T X 2 :=
  realize T X H.connected 2 le_rfl H.occurrences fun j => ⟨H.torus.rank, H.other j⟩

private theorem zero_occurrences (s : B.Swap x) (hx : x.G.degree = 0) :
    ∃ f : s.old.Occ ≃ (B.packet x).Occ, ∀ j, s.old.label j = (B.packet x).label (f j) := by
  have he := s.phi_zero hx
  obtain ⟨φ, ht, hs, q⟩ := s
  change φ = x.ψ at he
  subst φ
  exact ⟨Equiv.refl _, fun _ => rfl⟩

def Endpoint : Prop :=
  ∀ (H : B.C.G), B.index H = oddSO 0 → ∀ h, Torus (T.chart H h) 0

def zeroRealization (he : Endpoint T) (hx : x.G = oddSO 0) : Realization T X 0 := by
  have hi : B.index (B.P x).group = oddSO 0 := (B.group_eq x).trans hx
  have h : B.C.kind (B.P x).group ≠ .evenO := by
    rw [B.kind, hi]
    simp [Index.kind]
  have hf := zero_occurrences X.swap (by rw [hx]; rfl)
  exact realize T X h 0 (by decide) hf.choose fun j =>
    ⟨(he _ hi h).rank, hf.choose_spec j⟩

set_option maxHeartbeats 1200000 in
/-- The ordinary odd orthogonal application needs only the constituent
comparison on the main row and the trivial split torus at SO₁. -/
theorem ordinary_application
    (L : LocalSystem.{u,v,w,i,g,max (u+1) r,o,a} (localWeilGroup F))
    (endpoint : ∀ H, (L.table none).index H = splitEven 0 →
      Nonempty (((L.table none).Y.group H).X ≃* (Fin 0 → F.Carrier) ≃ₗ[F.Carrier] (Fin 0 → F.Carrier)))
    (M : (L.table none).OrdinaryCatalog) (Y : Data F M)
    (C : Comparisons (localWeilGroup F)) (hb : (L.row.claims C).Below (oddSO 1))
    (hearly : L.row.Early C (oddSO 1)) (ho : L.OrdinaryPlane M) (he : Endpoint Y.operators) :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    let D := L.transfer none
    let U := family Y
    ∃ (c : x.G.CoTempered x.ψ) (cl : Closed (n := 2) D x),
      ∀ Z : Augmentation (D.gl x),
      InducedPacket Y.operators (U.source x le_rfl c) →
      U.PrincipalTranspose D x le_rfl c (planeEuler (D := D) Z) →
      U.EndoscopicTranspose D x le_rfl c cl →
      L.row.Character x.G x.ψ ∧ L.PointCharacter x.G x.ψ ∧
      L.ArthurTrace ∧ ((L.table none).packet x).MultiplicityFree ∧
      (U.source x le_rfl c).Prescribed U.J ∧
      ∀ f, (D.L x).extendedTheta f = -planeEuler (D := D) Z f := by
  intro x D U
  obtain ⟨c, cl, app⟩ := application L endpoint M Y C hb hearly
  refine ⟨c, cl, ?_⟩
  intro Z A hp hm
  have whole (y : Key (W := localWeilGroup F) none) (b : y.G.degree ≤ 2)
      (cy : y.G.CoTempered y.ψ) (hy : y = x) :
      Realization Y.operators (U.source y b cy) 2 := by
    subst y
    exact A.realization
  apply app Z A.realization _ _ hp hm
  · intro s
    obtain ⟨h0, hn⟩ := L.ordinaryPlane_keys M ho s
    split
    · rename_i hs
      exact whole _ _ _ (h0 hs).1
    · rename_i hs
      exact zeroRealization Y.operators _ he (hn hs).1
  · intro s
    obtain ⟨h0, hn⟩ := L.ordinaryPlane_keys M ho s
    split
    · rename_i hs
      exact zeroRealization Y.operators _ he (h0 hs).2
    · rename_i hs
      exact whole _ _ _ (hn hs).2

end Langlands.Endoscopy.Classification.PadicPlane
