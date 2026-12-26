import Langlands.Endoscopy.Tempered.SignedTableActionStatement
import Langlands.Endoscopy.Tempered.SignedResidualPacketProof
import Langlands.Endoscopy.Tempered.SignedBlockLines
import Langlands.Endoscopy.Tempered.SignedWhittakerProof
import Langlands.Endoscopy.Tempered.ShiftedRealizationProof
import Langlands.Endoscopy.Tempered.OuterJacquetTest
import Langlands.Endoscopy.Tempered.OuterEquationApplication
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Whittaker.Transport

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker
open scoped TensorProduct Classical

universe u v w i g r o a j t q f k m l d

private theorem ordinaryTwo {G : Type*} [Group G] {U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hp : Outer.Preserves δ U χ) (hsq : δ ^ 2 = 1)
    [FiniteDimensional ℂ (functionals U χ ρ)] (hd : Module.finrank ℂ (functionals U χ ρ) ≤ 2)
    (S : ρ.IntertwiningMap ρ) (L : functionals U χ ρ) (f : V)
    (hf : L.val f ≠ 0) (he : L.val (S f) = L.val f)
    (hz : L.val (ρ δ f) = 0) (hz' : L.val (S (ρ δ f)) = 0)
    (ℓ : functionals U χ ρ) (x : V) : ℓ.val (S x) = ℓ.val x := by
  have hδ (y : V) : ρ δ (ρ δ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, ← sq, hsq, map_one, Module.End.one_apply]
  let T : ℂ × ℂ →ₗ[ℂ] functionals U χ ρ :=
    (LinearMap.fst ℂ ℂ ℂ).smulRight L + (LinearMap.snd ℂ ℂ ℂ).smulRight (Outer.pullback hp ρ L)
  have hT (z : ℂ × ℂ) (y : V) : (T z).val y = z.1 * L.val y + z.2 * L.val (ρ δ y) := rfl
  have hi : Function.Injective T := by
    intro b c h
    have h₁ := congrArg (fun t : functionals U χ ρ => t.val f) h
    have h₂ := congrArg (fun t : functionals U χ ρ => t.val (ρ δ f)) h
    simp only [hT, hδ, hz, mul_zero, add_zero, zero_add] at h₁ h₂
    exact Prod.ext (mul_right_cancel₀ hf h₁) (mul_right_cancel₀ hf h₂)
  have hdim : Module.finrank ℂ (functionals U χ ρ) ≤ Module.finrank ℂ (ℂ × ℂ) := by
    simpa [Module.finrank_prod] using hd
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hdim)).mp hi
  obtain ⟨b,hb⟩ := onto (functionalsComap S L)
  have eq (y : V) : L.val (S y) = b.1 * L.val y + b.2 * L.val (ρ δ y) := by
    rw [← functionalsComap_apply, ← hb, hT]
  have h₁ : b.1 = 1 := by
    have h := eq f
    rw [he, hz, mul_zero, add_zero] at h
    exact mul_right_cancel₀ hf (h.symm.trans (one_mul _).symm)
  have h₂ : b.2 = 0 := by
    have h := eq (ρ δ f)
    rw [hz', hz, hδ, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hf
  have hL (y) : L.val (S y) = L.val y := by rw [eq, h₁, h₂, one_mul, zero_mul, add_zero]
  obtain ⟨z,rfl⟩ := onto ℓ
  rw [hT, hT, ← S.isIntertwining, hL, hL]

set_option maxHeartbeats 2200000 in
private theorem ordinaryFix {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Subgroup G} {χ : U →* ℂˣ} {P : Parabolic G} {u : Lift P P}
    {τ : Representation ℂ P.M V} {T : (P.ind τ).IntertwiningMap (P.ind (u.act τ))}
    {ω : Module.Dual ℂ V} (h : TableEquationData U χ P u τ T ω)
    (E : (u.act τ).Equiv τ) (hω : ω ≠ 0) (hw : ω.comp E.toLinearMap = ω)
    (ℓ : functionals U χ (P.ind τ)) (x) : ℓ.val (u.selfMap τ T E x) = ℓ.val x := by
  obtain ⟨hs,hP,C,Λ,Λu,hd,hcell,hk,hΛ,hΛu,he,hdim⟩ := h
  have hw' : ω.comp E.symm.toLinearMap = ω := by
    ext v
    have h : ω (E (E.symm v)) = ω (E.symm v) := LinearMap.congr_fun hw (E.symm v)
    rw [E.apply_symm_apply] at h
    exact h.symm
  let L := functionalsComap (P.map E.symm) Λu
  have hS (y) : L.val (u.selfMap τ T E y) = Λ.val y := by
    have hmap : P.map E.symm (u.selfMap τ T E y) = T y := by
      apply Subtype.ext
      apply Subtype.ext
      funext g
      exact E.symm_apply_apply (P.eval (u.act τ) (T y) g)
    change Λu.val (P.map E.symm (u.selfMap τ T E y)) = _
    rw [hmap]
    exact LinearMap.congr_fun he y
  rcases hdim with ⟨hrank,hne⟩ | ⟨hfin,hrank,H,δ,hu,hinside,hl,hout,hsq,hpres⟩
  · have heq : L = Λ := Subtype.ext (jacquetValue_comp_map C χ P E.symm hΛu hΛ hrank
      hP hd hcell hk hs hw' hω)
    rw [heq] at hS
    obtain ⟨b,hb⟩ := (finrank_eq_one_iff_of_nonzero' Λ hne).mp hrank ℓ
    rw [← hb]
    exact congrArg (b * ·) (hS x)
  have hδ' := hpres.inv_of_sq hsq
  have hgu : ∀ n ∈ C.domain, δ * n * δ⁻¹ ∈ U := fun _ hn => hpres.conj_mem (C.le hn)
  obtain ⟨f,hf,heq,hz⟩ := outerJacquetTest C (C.conj δ hgu) χ P (P.conj δ)
    (P.conjugator δ) (C.conjEquiv δ hgu) hu hout hl hpres rfl (fun _ => rfl)
    (C.measurePreserving_conjEquiv δ hgu) hP hd hcell hk τ (u.act τ) E.symm ω Λu
    (P.conjFunctional δ hδ' Λ) hs hω hw' hΛu (hΛ.conj δ hpres hδ')
  obtain ⟨hz₁,hz₂⟩ := hz hinside
  refine ordinaryTwo hpres hsq hrank (u.selfMap τ T E) L f hf ?_ hz₁ ?_ ℓ x
  · rw [P.conjFunctional_left, Parabolic.conjugator_rep, P.ind_ind, inv_mul_cancel,
      map_one, Module.End.one_apply] at heq
    exact (hS f).trans heq.symm
  · have hi : δ⁻¹ = δ := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hsq])
    rw [P.conjFunctional_left, hi] at hz₂
    exact (hS _).trans hz₂

/-- If every ambient Whittaker functional is fixed, so is each generic
summand, with no multiplicity or dimension restriction. -/
theorem fixesGeneric_of_all {G : Type*} [Group G] [TopologicalSpace G]
    {J : Type*} {X : J → Type*} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    {R : ∀ b, Representation ℂ G (X b)} (T : ∀ b, (R b).IntertwiningMap (R b))
    (D : ∀ b, Splitting (R b)) (U : Subgroup G) (χ : U →* ℂˣ)
    (h : ∀ b (ℓ : functionals U χ (R b)) v, ℓ.val (T b v) = ℓ.val v) :
    FixesGeneric T D U χ := by
  rintro ⟨b,i⟩ ha y
  let S := D b
  have hi : Nontrivial (functionals U χ (S.rep i)) := ha
  obtain ⟨ℓ,hℓ⟩ := exists_ne (0 : functionals U χ (S.rep i))
  let E := (T b).comp (S.inc i) - S.inc i
  have noLeftInv (p : (R b).IntertwiningMap (S.rep i)) (hp : ∀ z, p (E z) = z) : False := by
    apply hℓ
    refine Subtype.ext (LinearMap.ext fun z => ?_)
    have he : (functionalsComap p ℓ).val (E z) = ℓ.val z := by
      rw [functionalsComap_apply, hp]
    rw [← he]
    change (functionalsComap p ℓ).val (T b (S.inc i z) - S.inc i z) = 0
    rw [map_sub, h, sub_self]
  have hE : E y = 0 := by
    rw [← S.total (E y)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := S.irr i
    have := S.irr j
    let F := (S.proj j).comp E
    rcases Representation.IsIrreducible.bijective_or_eq_zero F with hbij | hzero
    · let e := F.ofBijective hbij
      exact (noLeftInv (e.symm.toIntertwiningMap.comp (S.proj j))
        (fun z => e.toLinearEquiv.symm_apply_apply z)).elim
    · have hz : S.proj j (E y) = 0 := congrArg (fun f => f y) hzero
      rw [hz, map_zero]
  exact sub_eq_zero.mp hE

/-- Transport the ordinary equation to the packet model when the
inducing equivalence fixes the Jacquet functional. -/
theorem ordinaryModel {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Subgroup G} {χ : U →* ℂˣ}
    {P : ParabolicModel G M} (Z : P.GenericModel) (π : Representation ℂ M V)
    (S : (P.ind π).IntertwiningMap (P.ind π)) (u : Lift Z.D Z.D)
    (T : (Z.D.ind (Z.rep π)).IntertwiningMap (Z.D.ind (u.act (Z.rep π))))
    {ω : Module.Dual ℂ V} (hJ : TableEquationData U χ Z.D u (Z.rep π) T ω)
    (E : (u.act (Z.rep π)).Equiv (Z.rep π)) (hω : ω ≠ 0) (hw : ω.comp E.toLinearMap = ω)
    (hS : ∀ f, u.selfMap (Z.rep π) T E (Z.toD (Z.rep_levi π) f) = Z.toD (Z.rep_levi π) (S f))
    (ℓ : functionals U χ (P.ind π)) (v) : ℓ.val (S v) = ℓ.val v := by
  let L := functionalsComap (Z.fromD (Z.rep_levi π)) ℓ
  exact (congrArg L.val (hS v).symm).trans (ordinaryFix hJ E hω hw L _)

set_option maxHeartbeats 6500000 in
theorem signedTableAction : SignedTableActionStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k,m,l,d} := by
  intro W _ _ K B D R x _ p z ht hx htemp y hp hmf ecr ε hc N₀ ξ h₀ sel houter θ S N ψ hcoords
    Y F desc lifts prod A η hN hN₀
  obtain ⟨small,temp,_,degrees,_,_,resfix⟩ := signedResidualPacket B D x (p.proper ht)
    hx htemp hp hmf ecr z.s₀ ε hc N₀ ξ h₀ sel houter
  obtain ⟨_,line,fix,_⟩ := signedBlockLines p R.linear ht θ S N ψ hcoords
  have inv := fun j => (fix Y desc j).1
  have scalar (b : (B.packet y).Occ) := F.scalarAt_sign lifts inv (ecr y rfl small temp) prod
    (c := (B.packet y).toSupport b) (k := b) rfl
    (fun _ h => congrArg (B.packet y).pairing (hmf (congrArg Subtype.val h)))
  refine ⟨small, fun j => (degrees j).1, scalar, ?_⟩
  have hw (c : p.Class) (Ω : functionals A η (R.linear.inducing p c)) :
      Ω.val.comp (R.shifted p z.toWeyl z.s₀ ε c) = Ω.val := by
    obtain ⟨k,hk⟩ := c.property
    have hc' : c = (B.packet y).toSupport k := Subtype.ext hk.symm
    subst c
    let c := (B.packet y).toSupport k
    have hz := scalar k
    let L := fun b => functionals (N b) (ψ b) (R.linear.factor b).representation
    let V := (B.group p.residual).model c.val
    let ρ := ((B.group p.residual).model c.val).representation
    let q := B.sign p.residual k z.s₀
    let left (y : V) := Ω.val.comp (TensorProduct.mk ℂ (R.linear.tensor p) V |>.flip y)
    have hleft (y : V) : (left y).comp (Y.signed z.toWeyl).toLinearMap = left y := by
      apply signedWhittaker p.gl Y.T L line (fun j => (fix Y desc j).2)
      intro a j n v
      obtain ⟨m, hm, hm'⟩ := hN j n
      let b := PiTensorProduct.tprod ℂ (Function.update a j v)
      have eq := Ω.property m (b ⊗ₜ[ℂ] y)
      rw [hm, hm'] at eq
      unfold GeneralLinear.inducing at eq
      rw [Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply,
        FiniteTensor.external_mulSingle, FiniteTensor.map_slot_tprod_update] at eq
      exact eq
    let right (b : R.linear.tensor p) := Ω.val.comp (TensorProduct.mk ℂ (R.linear.tensor p) V b)
    have hright (b : R.linear.tensor p) : right b ∈ functionals N₀ ξ ρ := by
      intro n y
      obtain ⟨m, hm, hm'⟩ := hN₀ n
      have eq := Ω.property m (b ⊗ₜ[ℂ] y)
      rw [hm, hm'] at eq
      unfold GeneralLinear.inducing at eq
      rw [Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply] at eq
      exact eq
    apply TensorProduct.ext'
    intro b y
    have eq : Ω.val ((Y.signed z.toWeyl b) ⊗ₜ[ℂ] (ρ ε y)) = Ω.val (b ⊗ₜ[ℂ] (ρ ε y)) :=
      LinearMap.congr_fun (hleft (ρ ε y)) b
    have hr : Ω.val (b ⊗ₜ[ℂ] (q • ρ ε y)) = Ω.val (b ⊗ₜ[ℂ] y) :=
      LinearMap.congr_fun (resfix k ⟨right b, hright b⟩) y
    rw [TensorProduct.tmul_smul, map_smul] at hr
    unfold Transfers.Operators.shifted
    rw [show (R.extension p _ _ c).toLinearMap = _ from hz]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, GeneralLinear.inducing,
      GeneralLinear.Twists.levi, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply, LinearEquiv.refl_apply]
    change q • Ω.val (Y.signed z.toWeyl b ⊗ₜ[ℂ] ρ ε y) = Ω.val (b ⊗ₜ[ℂ] y)
    rw [eq, hr]
  refine ⟨hw, ?_⟩
  intro U χ hdata
  have he : ε ^ 2 = 1 := by
    rcases hc with ⟨_,h⟩ | ⟨_,_,_,_,_,e,_,_,h₂,hr⟩
    · rw [h, one_pow]
    rw [hr]
    split
    · rw [one_pow]
    · exact h₂
  have hfix (c : p.Class) (ℓ : functionals U χ (R.ind p c)) (v) :
      ℓ.val (R.selfMap p z c v) = ℓ.val v := by
    by_cases hnt : Nontrivial (functionals U χ (R.ind p c))
    case neg =>
      have := not_nontrivial_iff_subsingleton.mp hnt
      rw [Subsingleton.elim ℓ 0]
      rfl
    obtain ⟨Z,u,ω,hω,hu,hJ⟩ := hdata c hnt
    obtain ⟨E,hE,hS⟩ := shiftedRealization R p z ε he c Z u hu
    exact ordinaryModel Z.model (R.linear.inducing p c) (R.selfMap p z c) u
      (u.normalizedOperator _ (Z.family _) (Z.scalar z.toWeyl)) hJ E hω
      (by rw [hE]
          exact hw c ω) hS ℓ v
  exact ⟨hfix, fun c Δ => fixesGeneric_of_all _ Δ U χ (fun h => hfix (c h))⟩

end Langlands.Endoscopy.Tempered
