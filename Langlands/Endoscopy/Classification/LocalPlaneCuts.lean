import Langlands.Endoscopy.Classification.LocalPlaneBorel
import Langlands.Endoscopy.Classification.LocalPlaneInduction
import Langlands.LocalField.Canonical

/-! # Ordinary p-adic Arthur plane with the GL₂ cut distribution -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.Classification.PadicPlane
open Parameter Packet Index PacketTable.AubertFamily Langlands.Weil.Local
open Aubert.ActualCutComplex BaseChange
open scoped PadicField.CanonicalLocalField
universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {B : PacketTable.{u,v,w,i,g,max (u+1) r,o} (W := localWeilGroup F) none}
    {D : B.Transfers.{u,v,w,i,g,max (u+1) r,o,a}} {x : Key (W := localWeilGroup F) none}
    {s : B.Swap x}
    (Y : PacketTable.GLComparison.{u,v,w,i,g,max (u+1) r,o,a,u,max (u+1) r}
      D s F.canonicalTopologicalData)

/-- Conditions on the standard GL realization. The complete flag term
uses the input representation in the source chart. -/
structure Standard : Prop where
  pinned : ∀ g, Y.X.θ g = Shimura.KottwitzDual.twist x.G.degree F.Carrier g
  source : ∀ z, (D.gl s.original).extension z = z
  target : ∀ z, (D.gl x).extension z = z
  distinct : ¬ Nonempty (Y.X.A ≅
    SmoothRep.pullback Y.target ((D.gl x).glGroup.model (D.gl x).rep))
  occurs : SmoothRep.IsSubquotient
    (SmoothRep.pullback Y.target ((D.gl x).glGroup.model (D.gl x).rep))
    (finiteTerm.{u,max (u+1) r} F F.canonicalTopologicalData
      (shape (n := x.G.degree) Finset.univ) Y.X.A Y.X.finite).val

theorem Standard.detects (h : Standard Y) (hn : x.G.degree = 2) : Y.Detects (-1) := by
  refine Y.detects_borel ⟨hn, h.pinned, h.source, h.target⟩ ⟨?_, h.distinct, h.occurs⟩
  exact (isIrreducible_comp_continuousMulEquiv_iff _ Y.target).mpr
    (D.gl x).rep.val.exists_eq.choose_spec.choose

variable (L : LocalSystem.{u,v,w,i,g,max (u+1) r,o,a} (localWeilGroup F))
    (M : (L.table none).OrdinaryCatalog) (P : Data F M)

include M in
theorem ordinary_closed :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    Closed (n := 2) (L.transfer none) x := by
  intro x s
  have htw := (localFactors.{u,v,w,i,g,max (u+1) r,o,a} (L.table none)).1 M.weilTwists
  obtain ⟨hdeg, _, good⟩ := (localFactors (L.table none)).2.2 (L.transfer none) x s
  obtain ⟨hp, hm⟩ := good (L.presents none) htw (arthur_coTempered _)
  rw [show x.G.degree = 2 by rfl] at hdeg
  exact ⟨⟨hdeg ▸ Nat.le_add_right _ _, hp⟩, ⟨hdeg ▸ Nat.le_add_left _ _, hm⟩⟩

set_option maxHeartbeats 1400000 in
private def ordinary_rows (ho : L.OrdinaryPlane M) (he : Endpoint P.operators) :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    let D := L.transfer none
    let U := family P
    ∀ c : x.G.CoTempered x.ψ, InducedPacket P.operators (U.source x le_rfl c) →
      U.PlaneRows D x le_rfl c (ordinary_closed L M) P.operators.models := by
  intro x D U c A
  have whole (y : Key (W := localWeilGroup F) none) (b : y.G.degree ≤ 2)
      (cy : y.G.CoTempered y.ψ) (hy : y = x) :
      (U.source y b cy).PlaneComparison P.operators.models 2 := by
    subst y
    exact A.realization.comparison le_rfl
  refine ⟨rfl, A.realization.comparison le_rfl, ?_, ?_⟩
  · intro s
    obtain ⟨h0, hn⟩ := L.ordinaryPlane_keys M ho s
    split
    · rename_i hs
      exact whole _ _ _ (h0 hs).1
    · rename_i hs
      exact (zeroRealization P.operators _ he (hn hs).1).comparison (by decide)
  · intro s
    obtain ⟨h0, hn⟩ := L.ordinaryPlane_keys M ho s
    split
    · rename_i hs
      exact (zeroRealization P.operators _ he (h0 hs).2).comparison (by decide)
    · rename_i hs
      exact whole _ _ _ (hn hs).2

set_option maxHeartbeats 1800000 in
theorem cuts_application
    (endpoint : ∀ H, (L.table none).index H = splitEven 0 →
      Nonempty (((L.table none).Y.group H).X ≃* (Fin 0 → F.Carrier) ≃ₗ[F.Carrier] (Fin 0 → F.Carrier)))
    (C : Comparisons (localWeilGroup F)) (hb : (L.row.claims C).Below (oddSO 1))
    (hearly : L.row.Early C (oddSO 1)) (ho : L.OrdinaryPlane M) (he : Endpoint P.operators) :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    let D := L.transfer none
    let U := family P
    let c : x.G.CoTempered x.ψ := arthur_coTempered _
    let X := U.source x le_rfl c
    ∀ Z : PacketTable.GLComparison.{u,v,w,i,g,max (u+1) r,o,a,u,max (u+1) r}
        D X.swap F.canonicalTopologicalData,
      Standard Z → InducedPacket P.operators X →
      U.PrincipalTranspose D x le_rfl c Z.cuts →
      U.EndoscopicTranspose D x le_rfl c (ordinary_closed L M) →
      L.row.Character x.G x.ψ ∧ L.PointCharacter x.G x.ψ ∧
      L.ArthurTrace ∧ ((L.table none).packet x).MultiplicityFree ∧
      X.Prescribed U.J ∧ ∀ f, (D.L x).extendedTheta f = -Z.cuts f := by
  intro x D U c X Z hZ A hp hm
  have h0 : (L.table none).TrivialEndpoint := by
    intro H hH
    obtain ⟨α⟩ := endpoint H hH
    exact ⟨fun x y => α.injective (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩
  have hn : U.Normalized D x Z.cuts := by
    apply Z.normalized
    rw [(L.arthurSigns X U.J).2.1]
    exact Standard.detects Z hZ rfl
  let G : Index (Quadratic (localWeilGroup F)) := oddSO 1
  have conv (ψ : G.Param) : L.row.Character G ψ ↔ L.PointCharacter G ψ := by
    have h := (localIndex h0).2.2.2 D (G.key ψ)
    exact and_congr Iff.rfl (and_congr h.1.symm h.2.1.symm)
  have htemp := ((L.row.boundary C G).2.2 hb hearly).2.2.2.2
  obtain ⟨hold, _, hbij, _⟩ := htemp G le_rfl _ (deligne_tempered _)
  have hfree : ((L.table none).packet (G.key (plane _ false))).MultiplicityFree :=
    fun _ _ e => hbij.1 (Subtype.ext e)
  obtain ⟨hpair, hmf, hc, ht, hsign⟩ :=
    L.plane_of_rows h0 U c (ordinary_closed L M) _ Z.cuts (ordinary_rows L M P ho he c A)
      ((conv _).mp hold) hfree hn hp hm
  exact ⟨(conv _).mpr hc, hc, ht, hmf, hpair, hsign⟩

end Langlands.Endoscopy.Classification.PadicPlane
