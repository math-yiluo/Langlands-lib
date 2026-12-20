import Langlands.Endoscopy.CoTempered.SelectedReflection
import Langlands.Endoscopy.Classification.TraceScalarProof
import Langlands.Endoscopy.CoTempered.SelectedApplicationProof
import Langlands.Endoscopy.CoTempered.SelectedStandardProof

/-! # The selected standard and the normalized middle reflection in AGIKMS Lemma 6.4.3 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.SelectedReflection
open Langlands.Endoscopy.Classification
open scoped Classical
universe t v k i g r o a y
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  (R : D.Operators) {x : Key K}

/-- It suffices to check the scalar on the summands seen by `ι`. -/
private theorem across_sum {H : Type*} [Group H] {A U : Type*}
    [AddCommGroup A] [AddCommGroup U] [Module ℂ A] [Module ℂ U]
    {ρ : Representation ℂ H A} {σ : Representation ℂ H U}
    {J : Type*} [Fintype J] {W : J → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module ℂ (W j)] {τ : ∀ j, Representation ℂ H (W j)}
    (S : Summands ρ τ) (T : ρ.IntertwiningMap ρ) (ι : σ.IntertwiningMap ρ) (t : ℂ)
    (ht : ∀ b, ((S.proj b).comp ι = 0) ∨ (∀ y, T (S.inc b y) = t • S.inc b y)) (v) :
    T (ι v) = t • ι v := by
  rw [← S.total (ι v), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases ht b with h | h
  · have h' : S.proj b (ι v) = 0 := DFunLike.congr_fun h v
    rw [h', map_zero, map_zero, smul_zero]
  · exact h _

set_option maxHeartbeats 1200000 in
/-- A map from a packet member into the induction need not be supplied with
an index in the splitting. Its projections to inequivalent models vanish. -/
theorem any_copy (hm : (B.packet x).MultiplicityFree) (p : B.Presentation x)
    (N : p.Counts) (S : R.Splitting p N) (ha : R.Acts p N) (z : p.Word)
    (d : (B.packet p.residual).Occ) (l : (B.packet x).Occ)
    (ι : ((B.group x).model ((B.packet x).label l)).representation.IntertwiningMap
      (R.ind p ((B.packet p.residual).toSupport d))) (v) :
    R.selfMap p z ((B.packet p.residual).toSupport d) (ι v) =
      B.sign x l (p.component z) • ι v := by
  let c := (B.packet p.residual).toSupport d
  refine across_sum (S c) (R.selfMap p z c) ι (B.sign x l (p.component z)) ?_ v
  intro b
  by_cases h : (B.packet x).label l = N.label c.val b
  · have he : l = N.matchOcc ⟨d, b⟩ := hm (h.trans (N.preserves ⟨d, b⟩).symm)
    right
    subst l
    exact ha z ⟨d, b⟩ ((S c).inc b)
  · let σ := (B.packet x).label l
    let τ := N.label c.val b
    have h0 := (admissibleSchur (G := (B.group x).X) ((B.group x).model σ).representation
      σ.property (TraceScalarProof.model_isIrreducible _ _)).2.1
      ((B.group x).model τ).representation τ.property (TraceScalarProof.model_isIrreducible _ _)
      |>.2 (fun h' => h (TraceScalarProof.eq_of_equiv _ _ _ h')) (((S c).proj b).comp ι)
    exact Or.inl h0

/-- Any marked occurrence of the reflected block gives the same component
in the quotient. A block of the other type gives the neutral component. -/
theorem reflection_sign (l : (B.packet x).Occ) (p : B.Presentation x)
    (j : Fin p.t) (z : p.Word) (hz : p.word z = p.reflGen j)
    (e : Option (B.P x).I) (he : Marks (m := StarMember.ofKey B x l) e p j) :
    B.sign x l (p.component z) = (StarMember.ofKey B x l).value e := by
  have h := (p.componentHom_word z).symm.trans (congrArg p.componentHom hz)
  unfold PacketTable.sign
  by_cases hj : B.C.goodType (B.P x).group (p.gl j)
  · obtain ⟨k, hk, hkj⟩ := he.1 hj
    have he' : e = some k := eq_of_heq hk
    subst e
    have hgen := congrArg Multiplicative.toAdd (h.trans (p.componentHom_refl_good j hj))
    have hk' : (B.P x).family.gen (p.places (.inr (⟨j, hj⟩, false))) = (B.P x).family.gen k :=
      Packet.GoodFamily.gen_eq _ ((p.inserts ⟨j, hj⟩ false).trans hkj.symm)
    exact congrArg ((B.packet x).pairing l) (hgen.trans hk')
  · have he' : e = none := he.2 hj
    subst e
    exact congrArg ((B.packet x).pairing l)
      (congrArg Multiplicative.toAdd (h.trans (p.componentHom_refl_bad j hj)))

set_option maxHeartbeats 800000 in
/-- Transport the scalar of the normalized reflection to the prescribed
coordinates on the middle representation. -/
theorem in_coordinates (hreg : (B.group x).haar.Regular) (hecr : D.ECR2 x) (ha : R.ALIR x)
    (hm : (B.packet x).MultiplicityFree)
    (m : StarMember.{g,r,i,o}) (l : (B.packet x).Occ) (h : m = StarMember.ofKey B x l)
    (e : Option m.J) (Y : SmoothRep.{0,g,y} ℂ m.group.X)
    (A : Y.representation.IntertwiningMap Y.representation)
    (hr : Middle R (x := x) (m := m) (Y := Y) e A (congrArg StarMember.group h))
    (ι : m.rep.representation.IntertwiningMap Y.representation) (v) :
    A (ι v) = m.value e • ι v := by
  subst m
  obtain ⟨p, j, z, d, hz, he, E, hE⟩ := hr
  obtain ⟨N, hN⟩ := ha.1 p
  obtain ⟨S⟩ := hN.1
  have ht := traceScalar R x hreg hecr ha hm p N ⟨S⟩
  have hact := any_copy R hm p N S ht z d l (E.toIntertwiningMap.comp ι) v
  have hs := reflection_sign l p j z hz e he
  have hscalar := congrArg (fun t : ℂ => t • E (ι v)) hs
  exact E.toLinearEquiv.injective ((hE (ι v)).trans
    (hact.trans (hscalar.trans (map_smul E.toLinearEquiv _ (ι v)).symm)))

/-- At equal degree the family data determine the full group index. -/
theorem same_index {G H : Index (Quadratic V)} (h : G.SameFamily H)
    (hd : G.degree = H.degree) : G = H := by
  cases G <;> cases H <;> simp_all [Index.SameFamily, Index.degree]

/-- Obtain both distributional relations and multiplicity freeness at a
tempered key in the given family through the ambient standard degree. -/
theorem tempered_input (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (hp : L.PacketInput G) (ht : L.TemperedInput G)
    (s : Key K) (hf : G.SameFamily s.G) (hd : s.G.degree ≤ G.degree)
    (hs : s.G.Tempered s.ψ) :
    (L.transfer K).ECR2 s ∧ (L.ops K).ALIR s ∧ ((L.table K).packet s).MultiplicityFree := by
  obtain ⟨H, rfl, ψ⟩ := s
  have hm := (ht H hd ψ hs).2.2.1.1
  have hr : L.Relations H ψ := by
    rcases lt_or_eq_of_le hd with h | h
    · exact hp.2 H h ψ
    · have he : G = H := same_index hf h.symm
      subst H
      exact hp.1 ψ hs
  exact ⟨hr.1.2.2, hr.2, fun _ _ h => hm (Subtype.ext h)⟩

end Langlands.Endoscopy.CoTempered.SelectedReflection

namespace Langlands.Endoscopy.CoTempered
open SelectedReflection

set_option maxHeartbeats 1200000 in
/-- AGIKMS Lemma 6.4.3 from the selected image data and the realization of
the odd middle operator as a single reflection in the same packet system. -/
theorem selectedReflection : SelectedReflectionStatement := by
  intro V _ _ L G ψ hp ht B p X H M C Q U hv hj hr hm T hgl hev hodd
  refine ⟨?_, fun heven => ?_⟩
  swap
  · apply DFunLike.ext
    intro f
    change M.top f = f
    apply T.faithful
    funext x
    rw [T.viewTop, hgl, hev heven]
    change TensorProduct.map (LinearMap.id : T.U →ₗ[ℂ] T.U) LinearMap.id
      (T.view f x) = T.view f x
    rw [TensorProduct.map_id]
    rfl
  obtain ⟨hlp, hnz, hstd, hcompl, htr⟩ := selectedApplication X M C Q U hj hr hm
  refine selectedStandard X M C hv hlp hnz hstd hcompl htr T hgl hev ?_
  intro ho
  obtain ⟨hd, hsc, hmid⟩ := hodd ho
  obtain ⟨he, ha, hf⟩ := tempered_input L G hp ht H.τ H.same (H.degreeτ.le.trans hd) H.temp
  let : SecondCountableTopology (B.group H.τ).X := hsc
  have hreg : (B.group H.τ).haar.Regular := inferInstance
  exact in_coordinates (L.ops G.extension) hreg he ha hf X.residual H.residualOcc H.residual
    X.eτ T.Y T.midOp hmid T.ι

end Langlands.Endoscopy.CoTempered
