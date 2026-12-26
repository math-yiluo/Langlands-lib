import Langlands.Endoscopy.Tempered.InducedDeterminantStatement
import Langlands.Endoscopy.Tempered.InducedStageProof
import Langlands.Endoscopy.Tempered.InducedLabelsProof
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof
import Langlands.Representation.Twist.Definitions

/-! # Detecting the twist by its action on embedded summands -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet TraceScalarProof

universe u v w i g r o a

namespace InducedLabels

private theorem hitSummand (L : LocalGroup.{g}) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] (l : J → LocalGroup.Irr.{g,r} L)
    (S : Summands ρ (fun k => (L.model (l k)).representation)) (σ : LocalGroup.Irr.{g,r} L)
    (ι : (L.model σ).representation.IntertwiningMap ρ) {y : L.model σ} (hy : ι y ≠ 0) :
    ∃ k, l k = σ := by
  by_contra! h
  apply hy
  rw [← S.total (ι y)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : ¬ Nonempty ((L.model σ).representation.Equiv (L.model (l k)).representation) :=
    fun h' => h k (eq_of_equiv L _ _ h').symm
  have hzero := ((admissibleSchur (G := L.X)) _ σ.property (model_isIrreducible L σ)).2.1 _
    (l k).property (model_isIrreducible L (l k)) |>.2 hne ((S.proj k).comp ι)
  have hv := congrArg (fun f : (L.model σ).representation.IntertwiningMap
    (L.model (l k)).representation => f y) hzero
  simp only [Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at hv
  rw [hv, map_zero]

private theorem eq_zero_of_image_zero {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (E : V ≃ₗ[ℂ] Z) {v : V} (h : E v = 0) : v = 0 :=
  E.injective (h.trans (map_zero E).symm)

private theorem nonzero_inc {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {J : Type*} [Fintype J] {U : J → Type*}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] {τ : ∀ j, Representation ℂ G (U j)}
    (S : Summands ρ τ) (j : J) {z : U j} (hz : z ≠ 0) : S.inc j z ≠ 0 := by
  intro h
  exact hz (by rw [← S.retract j z, h, map_zero])

private theorem transported_scalar {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (E : V ≃ₗ[ℂ] Z) (T : Module.End ℂ V) (T' : Module.End ℂ Z)
    {a b s : ℂ} {v : V} {z : Z} (h : z ≠ 0) (he : z = E v)
    (ht : T' (E v) = s • E (T v)) (hs : T v = a • v) (ht' : T' z = b • z) :
    b = s * a := by
  apply smul_left_injective ℂ h
  dsimp only
  rw [← ht', he, ht, hs, map_smul, mul_smul]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {q : B.Presentation x} {N : q.Counts}
    {χ : (B.group x).X →* ℂˣ} {hz : (B.P x).family.det (z _) = 0}

private theorem elementary {c d : q.Class} (E : (twist χ (R.ind q c)).Equiv (R.ind q d))
    (hr : ∀ k, DetCovariant R q χ hz E
      (q.residualGen (Multiplicative.ofAdd ((B.P q.residual).family.gen k))))
    (hf : ∀ j, B.C.goodType (B.P x).group (q.gl j) → DetCovariant R q χ hz E (q.reflGen j))
    (k : (B.P x).I) : ∃ n, (q.componentHom n).toAdd = (B.P x).family.gen k ∧
      DetCovariant R q χ hz E n := by
  obtain ⟨s, rfl⟩ := q.places.surjective k
  rcases s with k | ⟨j,b⟩
  · refine ⟨_, ?_, hr k⟩
    rw [q.componentHom_residual, toAdd_ofAdd, toAdd_ofAdd,
      q.blockInclusion.inclusion_gen]
    rfl
  · refine ⟨_, ?_, hf j.val j.property⟩
    rw [q.componentHom_refl_good j.val j.property, toAdd_ofAdd,
      q.gen_place (j := j) (k := j) rfl false b]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
private theorem twistOccurrence (S : R.Splitting q N) (hl : Labels R q N (B.packet x).pairing)
    (ht : DeterminantTransport R q χ hz) (t : B.S.DetTwist (B.P x).group)
    (he : ∀ σ : LocalGroup.Irr.{g,r} (B.group x),
      Nonempty (((B.group x).model (t.twist σ)).representation.Equiv
        (twist χ ((B.group x).model σ).representation))) (i : (B.packet x).Occ) :
    ∃ i', (B.packet x).label i' = t.twist ((B.packet x).label i) ∧
      (B.packet x).pairing i' = detCharacter B x hz * (B.packet x).pairing i := by
  obtain ⟨j, rfl⟩ := N.matchOcc.surjective i
  let c := (B.packet q.residual).toSupport j.1
  obtain ⟨d, E, hr, hf⟩ := ht c
  obtain ⟨a, ha⟩ := d.property
  have hd : d = (B.packet q.residual).toSupport a := Subtype.ext ha.symm
  subst d
  let d := (B.packet q.residual).toSupport a
  let L := B.group x
  let σ := N.label c.val j.2
  obtain ⟨e⟩ := he σ
  let ι := E.toIntertwiningMap.comp ((twistIntertwining χ ((S c).inc j.2)).comp e.toIntertwiningMap)
  have hι (y : L.model (t.twist σ)) : ι y = E ((S c).inc j.2 (e y)) := rfl
  have : (L.model (t.twist σ)).representation.IsIrreducible := model_isIrreducible _ _
  have : Nontrivial (L.model (t.twist σ)) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X)
    (L.model (t.twist σ)).representation.asModule
  obtain ⟨y, hy⟩ := exists_ne (0 : L.model (t.twist σ))
  have hne : ι y ≠ 0 := by
    rw [hι]
    intro h
    have h' := eq_zero_of_image_zero E.toLinearEquiv h
    exact nonzero_inc (S c) j.2 (fun h'' => hy (eq_zero_of_image_zero e.toLinearEquiv h'')) h'
  obtain ⟨b, hb⟩ := hitSummand L (N.label d.val) (S d) (t.twist σ) ι hne
  let j' : N.Occ := ⟨a,b⟩
  refine ⟨N.matchOcc j', ?_, ?_⟩
  · rw [N.preserves, N.preserves]
    exact hb
  apply (B.P x).family.addChar_ext
  intro k
  obtain ⟨n, hn, hcov⟩ := elementary E hr hf k
  have target : ∀ f : (L.model (t.twist σ)).representation.IntertwiningMap (R.ind q d),
      ∀ z, R.pairedOp q d n (f z) =
        (B.packet x).pairing (N.matchOcc j') (q.componentHom n).toAdd • f z := by
    rw [← hb]
    exact (hl j').2 n
  have source := (hl j).2 n ((S c).inc j.2) (e y)
  rw [← hn, AddChar.mul_apply]
  exact transported_scalar E.toLinearEquiv (R.pairedOp q c n) (R.pairedOp q d n)
    hne (hι y) (hcov ((S c).inc j.2 (e y))) source (target ι y)

end InducedLabels
open InducedLabels

/-- The packet facts needed before any supported comparison at this rank. -/
theorem inducedDeterminant : InducedDeterminantStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x q N hp ht hm hr hn hd S H ha htemp
  have free := free_of_disjoint (q := q) hm hn hd
  obtain ⟨ℓ, hl, _⟩ := inducedLabels R q N hn S H
  rw [ha.eq free hl] at hl
  refine ⟨⟨hp, fun _ _ => GoodFamily.addChar_sign _ _⟩, free,
    htemp.members hp ht hr S, hl, ?_⟩
  intro _ hreg χ hz hχ hcov
  obtain ⟨hi, hs, htw⟩ := residualSpectrum B x hreg
  obtain ⟨t, ht⟩ := htw χ hχ
  choose f hlabel hpair using twistOccurrence S hl hcov t ht
  have inv : Function.Involutive f := by
    intro j
    apply free
    rw [hlabel, hlabel, t.involutive]
  refine ⟨hi, hs, fun _ => ⟨χ, t, hχ, ht, ⟨⟨inv.toPerm f, hlabel, ?_⟩⟩⟩⟩
  intro j s
  change (B.packet x).pairing (f j) _ = _
  rw [hpair, AddChar.mul_apply]
  rfl

end Langlands.Endoscopy.Tempered
