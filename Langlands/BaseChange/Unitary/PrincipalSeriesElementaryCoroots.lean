import Langlands.BaseChange.Unitary.PrincipalSeriesRadicalSupport
import Langlands.BaseChange.Unitary.PrincipalSeriesFixedField

/-! # Valuations of elementary coroots

See `PrincipalSeriesElementaryCoroots.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear PrincipalSeries ValuativeRel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n} {e : C.MatrixEntry}

/-- The order conditions on a torus element representing the coroot at a uniformizer. -/
structure HasCorootOrders (C : SimilitudeModel S n) (e : C.MatrixEntry) (t : C.T) : Prop where
  first : C.diagonalOrd t e.1 e.2.1 = 1
  reflection : ∀ w i, C.diagonalOrd t w (C.entryReflectionFamily e w i) = -C.diagonalOrd t w i

variable [LinearOrder C.unitary.W]

/-- Anti-invariance and the first diagonal order determine the entire lattice value. -/
theorem MatrixChart.valuation_eq_entryCoroot {G : Type*} [Group G] [TopologicalSpace G]
    {B : BorelData G} (M : C.MatrixChart B) (T : TorusCoordinates B)
    (he : C.IsElementaryEntry e) {s : B.W} (hs : M.model.weylPerm s = C.entryReflectionFamily e)
    {t : B.borel.M} (ht : C.HasCorootOrders e (M.incl t)) :
    (T.valuation t).toAdd = M.entryCoroot T e := by
  let v := (T.valuation t).toAdd
  have hw : M.entryWeightHom T e v = 2 := by
    change M.latticeOrd T e.1 e.2.1 (T.valuation t).toAdd -
      M.latticeOrd T e.1 e.2.2 (T.valuation t).toAdd = 2
    rw [M.latticeOrd_valuation, M.latticeOrd_valuation, ← he.swap_endpoints.1,
      ht.reflection, ht.first]
    decide
  have hneg : (M.latticeAction T s (Multiplicative.ofAdd v)).toAdd = -v := by
    apply M.latticeOrd_injective T
    intro w i
    obtain ⟨j, rfl⟩ := (M.model.weylPerm s w).surjective i
    rw [M.latticeOrd_latticeAction, map_neg, hs]
    unfold v
    rw [M.latticeOrd_valuation, M.latticeOrd_valuation, ht.reflection, neg_neg]
  rw [M.latticeAction_entryReflectionFamily T he.lt.ne he.not_middle hs, hw, two_zsmul] at hneg
  change v = _
  funext i
  have hi := congrFun hneg i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi
  omega

omit [LinearOrder C.unitary.W] in
private theorem hasCorootOrders_of_conj {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (hs : C.entryReflectionFamily e = σ)
    (t : C.T)
    (hconj : C.principalSeriesBorel.leviConj (C.permRepresentative hσ).element t = t⁻¹)
    (hord : FML.ord (C.unitary.B e.1) ((C.toPi t e.1).val e.2.1 e.2.1) = 1) :
    C.HasCorootOrders e t := by
  constructor
  · have hn := (FML.ord_ne_top_iff _).mp (show FML.ord (C.unitary.B e.1)
        ((C.toPi t e.1).val e.2.1 e.2.1) ≠ ⊤ by rw [hord]; simp)
    rw [FML.ord_of_ne_zero _ hn, ← WithTop.coe_one, WithTop.coe_inj] at hord
    exact hord
  · intro w i
    have hc := congrArg (fun u : C.principalSeriesBorel.borel.M => (u : C.G)) hconj
    change (C.permElement hσ)⁻¹ * (t : C.G) * C.permElement hσ = ((t⁻¹ : C.T) : C.G) at hc
    rw [hs, ← C.diagonalOrd_inv_apply, C.diagonalOrd_eq_ord, C.diagonalOrd_eq_ord,
      ← C.toPi_permElement_conj_entry hσ, hc]

variable (C) {p q : Fin n}

theorem hasCorootOrders_split (w : C.unitary.PairedIndex) (hpq : q.val = p.val + 1)
    (x : (C.unitary.B w)ˣ) (hx : FML.ord (C.unitary.B w) (x : C.unitary.B w) = 1) :
    C.HasCorootOrders (w.val,p,q) (C.splitCoroot w hpq x) := by
  apply hasCorootOrders_of_conj (C.isMirrorFamily_splitPerm w p q)
    (C.entryReflectionFamily_split w p q) _ (C.leviConj_splitCoroot w hpq x)
  change FML.ord (C.unitary.B w) ((C.toPi (C.splitEmbedding w hpq (torusTwo x)) w).val p p) = 1
  rw [C.toPi_splitEmbedding_self]
  have h := blockEmbed_apply_range (pairEmbedding p q (ne_of_adjacent hpq)) (torusTwo x) 0 0
  exact (congrArg (FML.ord (C.unitary.B w)) h).trans hx

theorem hasCorootOrders_inert (w : C.unitary.FixedIndex) (hpq : q.val = p.val + 1) (hq : q < q.rev)
    (x : (C.unitary.B w)ˣ) (hx : FML.ord (C.unitary.B w) (x : C.unitary.B w) = 1) :
    C.HasCorootOrders (w.val,p,q) (C.inertCoroot w hpq hq x) := by
  apply hasCorootOrders_of_conj (C.isMirrorFamily_inertPerm w hpq hq)
    (C.entryReflectionFamily_inert w hpq hq) _ (C.leviConj_inertCoroot w hpq hq x)
  change FML.ord (C.unitary.B w) ((C.toPi (C.inertEmbedding w hpq hq (torusTwo x)) w).val p p) = 1
  rw [C.toPi_inertEmbedding_self]
  have h := (C.inertBlock_apply_left w hpq hq (torusTwo x) 0 p).trans
    (blockEmbed_apply_range (inertLeft hpq) (torusTwo x) 0 0)
  exact (congrArg (FML.ord (C.unitary.B w)) h).trans hx

variable (w : C.unitary.FixedIndex) {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  (P : UnramifiedFixedFieldParameter (C.unitary.B w) (C.unitary.fixedConj w w.property) L)

theorem hasCorootOrders_middle (hp : p.rev.val = p.val + 1)
    (x : Lˣ) (hx : FML.ord L (x : L) = 1) :
    C.HasCorootOrders (w.val,p,p.rev) (C.middleCoroot w hp P.toFixedFieldParameter x) := by
  apply hasCorootOrders_of_conj (C.isMirrorFamily_middlePerm w p)
    (C.entryReflectionFamily_middle w p) _ (C.leviConj_middleCoroot w hp P.toFixedFieldParameter x)
  change FML.ord (C.unitary.B w) ((C.toPi (C.middleEmbedding w hp (P.torus x)) w).val p p) = 1
  rw [C.toPi_middleEmbedding_self]
  have h := blockEmbed_apply_range (middlePair hp) (P.torus x : GL (Fin 2) (C.unitary.B w)) 0 0
  exact (congrArg (FML.ord (C.unitary.B w)) h).trans ((P.ord_embed x).trans hx)

theorem hasCorootOrders_odd (hp : p.rev.val = p.val + 2)
    (x : Lˣ) (hx : FML.ord L (x : L) = 1) :
    C.HasCorootOrders (w.val,p,p.rev) (C.oddCoroot w hp P x) := by
  apply hasCorootOrders_of_conj (C.isMirrorFamily_middlePerm w p)
    (C.entryReflectionFamily_middle w p) _ (C.leviConj_oddCoroot w hp P x)
  have h := C.oddEmbedding_entry w hp (P.coroot x) 0 0
  exact (congrArg (FML.ord (C.unitary.B w)) h).trans ((P.ord_embed x).trans hx)

/-- The parameter of a matrix root is the character value on any torus element with
these coroot orders. -/
theorem MatrixChart.z_eq_of_hasCorootOrders {G : Type*} [Group G] [TopologicalSpace G]
    {B : BorelData G} (M : C.MatrixChart B) {T : TorusCoordinates B} (R : RootData T)
    (he : C.IsElementaryEntry e) {s : B.W} (hs : M.model.weylPerm s = C.entryReflectionFamily e)
    {j : Fin R.count} (hj : R.root j = M.entryWeightHom T e)
    {t : B.borel.M} (ht : C.HasCorootOrders e (M.incl t)) (χ : B.UnramifiedCharacter) :
    R.z χ j = (χ.toMonoidHom t : ℂ) := by
  unfold RootData.z TorusCoordinates.atUniformizer
  congr 1
  apply T.toMonoidHom_eq_of_valuation_eq χ
  rw [T.valuation_uniformizer, M.coroot_eq_entryCoroot R he.lt.ne he.not_middle hj hs,
    ← M.valuation_eq_entryCoroot T he hs ht, ofAdd_toAdd]

end Langlands.BaseChange.Unitary.SimilitudeModel
