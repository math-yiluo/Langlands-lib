import Langlands.Endoscopy.CoTempered.OrderedImages

/-! # Concentration and correction on every embedded irreducible -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
open Langlands.Aubert.General MeasureTheory ComponentEuler
open scoped Classical
universe u v w i g r o j a l

namespace OrderedImages
section
variable {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type j} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (M : L.AubertModels.{g,max g r}) (Z : CenterRanks) (μ : Measure L.identity.toSubgroup)
    [μ.IsHaarMeasure] (π : L.Irr.{g,max g r}) (m n : ℕ)

local notation "A" => SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)
local notation "degree" => Complex.Degree C.P C.M C.U C.dec C.closed A
local notation "project" => Complex.terminalProjection C.P C.M C.U C.dec C.closed
  C.unimod C.anti C.mono A

private theorem vanish (E : ExactTerminal C (L.model π) n) (h : n < m) :
    Subsingleton (degree m) := by
  refine ⟨fun x y => funext fun s => ?_⟩
  exact (E.vanish s.1 (h.trans_eq s.2.symm)).elim _ _

private theorem concentration (a : LabelTerms C M π m Z μ) (b : ExactTerminal C (L.model π) n) :
    m = n := by
  have irr := (assigned_label C M π m Z μ a).irreducible
  have nt : Nontrivial ((C.connected.{j,g,r} m).obj A) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (C.fullObj m (L.model π)).representation.asModule
  have surj := Complex.terminalProjection_surjective C.P C.M C.U C.dec C.closed C.unimod C.anti
    C.mono A m
  rcases lt_trichotomy m n with h | h | h
  · have := vanish C π (m+1) m a.choose (Nat.lt_succ_self m)
    have hz (x : degree m) : project m x = 0 := by
      change x ∈ LinearMap.ker (project m).toLinearMap
      rw [Complex.terminalProjection_ker, ← b.exact_below m h]
      exact Subsingleton.elim _ _
    exfalso
    apply not_subsingleton ((C.connected.{j,g,r} m).obj A)
    refine ⟨fun x y => ?_⟩
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    exact (hz x).trans (hz y).symm
  · exact h
  · have := vanish C π m n b h
    exact (not_subsingleton ((C.connected.{j,g,r} m).obj A) surj.subsingleton).elim

end

section
variable {L : LocalGroup.{g}} {V : Type r} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ L.X V} {J : Type o} [Fintype J]
    (b : J → L.Irr.{g,r}) (S : Summands σ (fun k => (L.model (b k)).representation))

include S in
private theorem occurs (π : L.Irr.{g,r}) (f : (L.model π).representation.IntertwiningMap σ)
    (hf : Function.Injective f) : ∃ k, π = b k := by
  have hπ : (L.model π).representation.IsIrreducible := π.val.exists_eq.choose_spec.choose
  have part : ∃ k, (S.proj k).comp f ≠ 0 := by
    by_contra! z
    have : Nontrivial (L.model π) :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X) (L.model π).representation.asModule
    obtain ⟨x,hx⟩ := exists_ne (0 : L.model π)
    apply hx
    apply hf
    rw [map_zero, ← S.total (f x)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h : S.proj k (f x) = 0 := DFunLike.congr_fun (z k) x
    rw [h, map_zero]
  obtain ⟨k,hk⟩ := part
  have hb : (L.model (b k)).representation.IsIrreducible :=
    (b k).val.exists_eq.choose_spec.choose
  have bij := (Representation.IsIrreducible.bijective_or_eq_zero _).resolve_right hk
  exact ⟨k, Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hπ hb).mpr
      ⟨((S.proj k).comp f).ofBijective bij⟩).trans (b k).val.exists_eq.choose_spec.choose_spec))⟩

end

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {H H' : B.C.G}

private def modelAlong (e : H' = H) (π : B.S.Irr H') :
    SmoothRep.pullback (along (B := B) e) ((B.Y.group H').model π) ≅
      (B.Y.group H).model (show B.S.Irr H from e ▸ π) := by
  subst H'
  exact SmoothRep.mkIso (Representation.Equiv.refl _)

end

section
variable {L : LocalGroup.{g}} {L' : LocalGroup.{g}} {V U : Type r}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ L'.X V} {ρ : Representation ℂ L.X U}
    {J : Type o} [Fintype J] (b : J → L'.Irr.{g,r})
    (S : Summands σ (fun k => (L'.model (b k)).representation))
    (M : L.AubertModels.{g,r}) (e : L.X ≃ₜ* L'.X) (s : IsSmooth σ)
    (a : L'.Irr.{g,r} → L.Irr.{g,r})
    (G : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X) [G.Additive]
    (χ : L.X →* ℂˣ) (ho : IsOpen (χ.ker : Set L.X))

include S ho in
private theorem correct
    (total : (G.obj (SmoothRep.pullback e (SmoothRep.of σ s))).representation.Equiv (twist χ ρ))
    (src : ∀ π, SmoothRep.pullback e (L'.model π) ≅ L.model (a π))
    (values : ∀ k, Nonempty ((G.obj (L.model (a (b k)))).representation.Equiv
      (twist χ (M.sharp (a (b k))).representation))) :
    ∃ F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X, F.Additive ∧
      (∀ π : L'.Irr.{g,r}, ∀ f : (L'.model π).representation.IntertwiningMap σ, Function.Injective f →
        Nonempty ((F.obj (SmoothRep.pullback e (L'.model π))).representation.Equiv
          (M.sharp (a π)).representation)) ∧
      TerminalAction.Total (F.obj (SmoothRep.pullback e (SmoothRep.of σ s))).representation ρ := by
  have hi : IsOpen ((χ⁻¹).ker : Set L.X) := by
    have hk : ((χ⁻¹).ker : Set L.X) = (χ.ker : Set L.X) := by
      ext y
      change (χ y)⁻¹ = 1 ↔ χ y = 1
      exact inv_eq_one
    rw [hk]
    exact ho
  let F := SmoothRep.twistFunctor.{0,g,r} χ⁻¹ hi
  let _ : F.Additive := ⟨by intros; rfl⟩
  refine ⟨G ⋙ F, inferInstance, ?_, Or.inl ⟨(Langlands.twistEquiv χ⁻¹ total).trans
    (equivOfRepresentationEq (twist_inv_twist χ _))⟩⟩
  intro π f hf
  obtain ⟨k,rfl⟩ := occurs b S π f hf
  obtain ⟨value⟩ := values k
  exact ⟨(SmoothRep.equivOfIso ((G ⋙ F).mapIso (src (b k)))).trans
    ((Langlands.twistEquiv χ⁻¹ value).trans (equivOfRepresentationEq (twist_inv_twist χ _)))⟩

end
end OrderedImages
open OrderedImages

set_option maxHeartbeats 3600000 in
theorem orderedImages : OrderedImagesStatement.{u,v,w,i,g,r,o,j,a,l} := by
  refine ⟨OrderedImages.concentration.{g,max j r,j}, ?_⟩
  intro W _ _ K B T I x X J p Y q R h e₀ D M hM compat cmp
  obtain ⟨ι, lc, na, fi, lo, C, Z, μ, ha, labels, inductions⟩ := cmp
  refine ⟨⟨lc, na, ι, fi, lo, C, Z, μ, ha, labels⟩, M, hM, ?_⟩
  obtain ⟨N, ⟨S⟩, _⟩ := compat q
  let L := B.group x
  let L' := B.group X.swap.original
  let eq := B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)
  let e := along (B := B) eq
  let χ := Z.correction D
  intro d
  obtain ⟨s,n,E,⟨total⟩⟩ := inductions d
  let G := C.fullFunctor.{j,g,max j r} n
  let c := (B.packet q.residual).toSupport d
  let a : L'.Irr.{g,max j g r} → L.Irr.{g,max j g r} :=
    fun π => (show B.S.Irr (B.P x).group from eq ▸ π)
  have v := correct (L := L) (L' := L') (N.label c.val) (S c) M e s a G χ
    (ComponentAssignment.open_kernel D χ (Z.trivial_on D)) total (modelAlong (B := B) eq)
  suffices h : ∀ b, Nonempty ((G.obj (L.model (a (N.label c.val b)))).representation.Equiv
      (twist χ (M.sharp (a (N.label c.val b))).representation)) by
    obtain ⟨F,hF,hv,ht⟩ := v h
    exact ⟨e,F,s,hF,hv,ht⟩
  intro b
  let β := N.label c.val b
  let α := (show B.S.Irr (B.P x).group from eq ▸ β)
  have terms : ∃ m, LabelTerms.{g,max j r,j} C M α m Z μ := by
    have t := labels (N.matchOcc ⟨d,b⟩)
    change ∃ m, LabelTerms.{g,max j r,j} C M
      (show B.S.Irr (B.P x).group from eq ▸
        (B.packet X.swap.original).label (N.matchOcc ⟨d,b⟩)) m Z μ at t
    rw [N.preserves] at t
    exact t
  let u := modelAlong (B := B) eq β
  have part := ExactTerminal.summand.{g,j,max j r,_,_} (L := L) (S c) E b
    (L.model α) (SmoothRep.equivOfIso u)
  obtain ⟨m,tm⟩ := terms
  have mn := OrderedImages.concentration.{g,max j r,j} C M Z μ α m n tm part
  subst m
  exact (assigned_label.{g,max j r,j} C M α n Z μ tm).assigned (Z.trivial_on D)

end Langlands.Endoscopy.CoTempered
