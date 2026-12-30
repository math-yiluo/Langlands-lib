import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.BaseChange.SigmaLiftTransport
import Mathlib.Logic.Small.Set

/-! # Reduction of simultaneous generation by descent of inducing dimension -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis HarishChandraSchwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

private theorem Pullback.trans {E B A : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A] [Module ℝ A]
    {Λ : AddSubgroup E} {Γ : AddSubgroup B} {Δ : AddSubgroup A}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {g : RealTorus Γ → V} {f : RealTorus Λ → V} {h : RealTorus Δ → V}
    (hg : Pullback g f) (hf : Pullback f h) : Pullback g h := by
  obtain ⟨c,t,p,r,y,hr,hg⟩ := hg
  obtain ⟨a,s,q,l,z,hl,hf⟩ := hf
  refine ⟨c * a * phase z t, s + l t, p.comp q, l.comp r, y + p z, ?_, ?_⟩
  · intro x ν
    exact (hl x (r ν)).trans (hr (q x) ν)
  intro ν
  have hy : phase (y + p z) ν = phase y ν * phase (p z) ν := by
    simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hg, hf, phase_add, hr, hy, map_add, ← add_assoc, AddMonoidHom.comp_apply]
  simp only [smul_smul]
  congr 1
  ring

section Transport
variable {C : Chart X} {τ σ : TemperedOmega.{u} C.N} (t : RealTorus C.lattice)
  (e : τ.π ≃ₗ[ℂ] σ.π)
  (he : ∀ g v, e (τ.π.representation g v) =
    phase (C.d ((Weighted.twistedHeight C.N.α).height g)) t • σ.π.representation g (e v))

include he in
private theorem transport (ν : RealTorus C.lattice) :
    ∃ A : sections C.Q C.d τ ν ≃ₗ[ℂ] sections C.Q C.d σ (t + ν),
      ∀ f x, (A f).val x = e (f.val x) := by
  have key (m : rationalPoints C.N.G) (v : τ.π) :
      e (inducingFactor C.Q C.d ν m • τ.π.representation m v) =
        inducingFactor C.Q C.d (t + ν) m • σ.π.representation m (e v) := by
    rw [map_smul, he, smul_smul, inducingFactor, inducingFactor, phase_add]
    congr 1
    ring
  let A : sections C.Q C.d τ ν →ₗ[ℂ] sections C.Q C.d σ (t + ν) :=
    { toFun := fun f => ⟨fun x => e (f.val x), f.property.1.comp e, by
        intro m a x
        dsimp only
        rw [f.property.2, key]⟩
      map_add' := fun f g => Subtype.ext (funext fun x => map_add e (f.val x) (g.val x))
      map_smul' := fun c f => Subtype.ext (funext fun x => map_smul e c (f.val x)) }
  have bij : Function.Bijective A := by
    constructor
    · intro f g h
      exact Subtype.ext (funext fun x => e.injective (congrArg (fun k => k.val x) h))
    intro g
    refine ⟨⟨fun x => e.symm (g.val x), g.property.1.comp e.symm, ?_⟩,
      Subtype.ext (funext fun x => e.apply_symm_apply (g.val x))⟩
    intro m a x
    apply e.injective
    dsimp only
    rw [key, e.apply_symm_apply, e.apply_symm_apply, g.property.2]
  exact ⟨LinearEquiv.ofBijective A bij, fun _ _ => rfl⟩

private theorem origin {R : ∀ ν, sections C.Q C.d τ 0 ≃ₗ[ℂ] sections C.Q C.d τ ν}
    {P : InducedAction C.lattice (rationalPoints X.G) (sections C.Q C.d τ 0)}
    (hP : Induces C.Q C.d τ R P) (ν : RealTorus C.lattice) (f : sections C.Q C.d τ 0)
    (x : rationalPoints X.G) :
    (R ν (P.origin ν f)).val ((rationalTwist X.α).right (C.Q.L.chart.j 1) x) =
      ((X.D.ω x : ℂ) * (C.Q.L.chart.root 1 : ℂ)) • τ.A ((R ν f).val x) := by
  have h := hP.2 ν 1 f _ 1 x (mul_one _)
  have h0 : (Weighted.twistedHeight C.N.α).height 1 = 0 := by
    change 0 + (Weighted.twistedHeight C.N.α).linear 0 = 0
    rw [map_zero, add_zero]
  simpa [h0, phase] using h

private theorem sameClass (S T : Series.{u} C) (hst : S.τ ∈ twistClass C.d T.τ) :
    Pullback (inducingTrace (M := X) S.action) (inducingTrace (M := X) T.action) := by
  obtain ⟨t, e, c, he, hc⟩ := hst
  obtain ⟨R, _, hR⟩ := S.induces
  obtain ⟨U, _, hU⟩ := T.induces
  refine ⟨c, t, .id _, .id _, 0, fun _ _ => rfl, ?_⟩
  intro ν
  obtain ⟨B, hB⟩ := transport (C := C) (τ := S.τ) (σ := T.τ) t e he ν
  let A := ((R ν).trans B).trans (U (t + ν)).symm
  have hA (f : sections C.Q C.d S.τ 0) (x : rationalPoints X.G) :
      (U (t + ν) (A f)).val x = e ((R ν f).val x) := by
    simp only [A, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hB]
  have inter (g : rationalPoints X.G) :
      A.toLinearMap.comp (S.action.ρ ν g) = (T.action.ρ (t + ν) g).comp A.toLinearMap := by
    apply LinearMap.ext
    intro f
    apply (U (t + ν)).injective
    apply Subtype.ext
    funext x
    change (U (t + ν) (A (S.action.ρ ν g f))).val x = (U (t + ν) (T.action.ρ (t + ν) g (A f))).val x
    rw [hA, hR.1, hU.1, hA]
  let E := Representation.Equiv.mk A inter
  have ho : E.toLinearEquiv.conj (S.action.origin ν) = (c : ℂ) • T.action.origin (t + ν) := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := A.surjective f
    change A (S.action.origin ν (A.symm (A g))) = (c : ℂ) • T.action.origin (t + ν) (A g)
    rw [A.symm_apply_apply]
    apply (U (t + ν)).injective
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := ((rationalTwist X.α).right_bijective (C.Q.L.chart.j 1)).2 x
    rw [hA, origin (C := C) hR, map_smul, hc, map_smul, Submodule.coe_smul_of_tower,
      Pi.smul_apply, origin (C := C) hU, hA, smul_comm]
  have h := BaseChange.twistedDistribution_eq_of_equivalent X.D.dg (S.action.admissible ν)
    (T.action.admissible (t + ν)) E (S.action.origin ν)
  rw [ho, BaseChange.twistedDistribution_smul] at h
  rw [show phase (0 : C.lattice) ν = 1 by simp [phase], one_smul]
  exact h.symm

end Transport

/-! ## Comparing compact open levels -/

private theorem level {U : Set (rationalPoints M.G)} (hu : U ∈ 𝓝 1) :
    ∃ H : CompactOpenSubgroup (rationalPoints M.G), ∀ m ∈ H.toSubgroup, m ∈ U := by
  obtain ⟨H,hc,hs⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints M.G)).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hu
  exact ⟨⟨H,hc⟩, fun _ hm => hs hm⟩

private theorem visible_some {τ : TemperedOmega.{u} M} (h : τ.π.IsIrreducible) :
    ∃ H : CompactOpenSubgroup (rationalPoints M.G), Visible H τ := by
  let : Nontrivial τ.π := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints M.G))
    τ.π.representation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : τ.π)
  obtain ⟨K,hK⟩ := τ.π.isSmooth v
  obtain ⟨H,hH⟩ := level (M := M) (K.isOpen.mem_nhds K.one_mem)
  exact ⟨H,v,hv,fun m => hK ⟨m.val,hH _ m.property⟩⟩

private theorem uniformLevel (C : Chart X) (H : CompactOpenSubgroup (rationalPoints X.G)) :
    ∃ J : CompactOpenSubgroup (rationalPoints C.N.G), ∀ m ∈ J.toSubgroup,
      (∀ ν, inducingFactor C.Q C.d ν m = 1) ∧ ∀ k ∈ C.Q.L.chart.K,
        k⁻¹ * C.Q.L.chart.i m * k ∈ H.toSubgroup := by
  let Y := rationalPoints C.N.G
  let Z := rationalPoints X.G
  let f : Y × Z → Z := fun p => p.2⁻¹ * C.Q.L.chart.i p.1 * p.2
  have hf : Continuous f := (continuous_snd.inv.mul
    (C.Q.L.chart.i.continuous.comp continuous_fst)).mul continuous_snd
  have hsub : ({1} : Set Y) ×ˢ (C.Q.L.chart.K : Set Z) ⊆ f ⁻¹' (H.1 : Set Z) := by
    rintro ⟨m,k⟩ ⟨hm,_⟩
    change m = 1 at hm
    change k⁻¹ * C.Q.L.chart.i m * k ∈ H.1
    simp [hm]
  obtain ⟨U,V,hu,_,hU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    C.Q.L.chart.compact (H.1.isOpen.preimage hf) hsub
  have hl : IsLocallyConstant (Weighted.twistedHeight C.N.α).height :=
    (Weighted.twistedHeight C.N.α).loc.comp ((Weighted.twistedHeight C.N.α).origin + ·)
  have h0 : (Weighted.twistedHeight C.N.α).height 1 = 0 := by
    change 0 + (Weighted.twistedHeight C.N.α).linear 0 = 0
    rw [map_zero, add_zero]
  obtain ⟨J,hJ⟩ := level (M := C.N) (((hu.inter
    (C.Q.L.chart.smooth.isOpen_fiber (C.Q.L.chart.root 1))).inter
    (hl.isOpen_fiber 0)).mem_nhds ⟨⟨hU rfl, rfl⟩, h0⟩)
  refine ⟨J, ?_⟩
  intro m hm
  obtain ⟨⟨hum,hr⟩,ht⟩ := hJ m hm
  change C.Q.L.chart.root m = C.Q.L.chart.root 1 at hr
  change (Weighted.twistedHeight C.N.α).height m = 0 at ht
  refine ⟨?_, fun k hk => hUV (a := (m,k)) ⟨hum,hV hk⟩⟩
  intro ν
  have hn : (C.Q.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (C.Q.L.chart.positive 1).ne'
  simp [inducingFactor,hr,ht,div_self hn,phase]

private theorem restriction_ne {C : Chart X} (S : Series.{u} C) {ν : RealTorus C.lattice}
    (f : sections C.Q C.d S.τ ν) (hf : f ≠ 0) :
    ∃ k ∈ C.Q.L.chart.K, f.val k ≠ 0 := by
  by_contra! h
  have hx : ∃ x, f.val x ≠ 0 := by
    by_contra! hz
    exact hf (Subtype.ext (funext hz))
  obtain ⟨x,hx⟩ := hx
  let A := {x | f.val x ≠ 0}
  have ho : IsOpen A := f.property.1 {v | v ≠ 0}
  have hp := ho.measure_pos X.D.dg ⟨x,hx⟩
  let : SecondCountableTopology C.Q.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology C.Q.L.chart.K := IsEmbedding.subtypeVal.secondCountableTopology
  let p := fun q : rationalPoints C.N.G × (C.Q.L.chart.U × C.Q.L.chart.K) =>
    C.Q.L.chart.i q.1 * C.Q.L.chart.uk q.2
  have hp' : Continuous p := C.Q.L.chart.i.continuous.comp continuous_fst |>.mul
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have he : p ⁻¹' A = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q hq
    apply hq
    change f.val (C.Q.L.chart.i q.1 * (q.2.1.val * q.2.2.val)) = 0
    rw [← mul_assoc, f.property.2, h _ q.2.2.property, map_zero, smul_zero]
  have hw : X.D.dg = (C.N.D.dg.prod (C.Q.L.chart.du.prod C.Q.L.chart.dk)).map p :=
    C.Q.measures.iwasawa
  rw [hw, Measure.map_apply hp'.measurable ho.measurableSet, he, measure_empty] at hp
  exact lt_irrefl _ hp

private theorem visible_induced (C : Chart X) (H : CompactOpenSubgroup (rationalPoints X.G)) :
    ∃ J : CompactOpenSubgroup (rationalPoints C.N.G), ∀ (S : Series.{u} C)
      (ν : RealTorus C.lattice) (τ : TemperedOmega.{u} X),
      Nonempty (τ.π.representation.Equiv (S.action.ρ ν)) → Visible H τ → Visible J S.τ := by
  obtain ⟨J,hJ⟩ := uniformLevel C H
  refine ⟨J, ?_⟩
  rintro S ν τ ⟨e⟩ ⟨v,hv,hfix⟩
  obtain ⟨R,_,hR⟩ := S.induces
  have hne : R ν (e v) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (R ν).injective]
    exact (map_ne_zero_iff _ e.toLinearEquiv.injective).mpr hv
  obtain ⟨k,hk,hk'⟩ := restriction_ne S _ hne
  refine ⟨_,hk',?_⟩
  intro m
  obtain ⟨hf,hg⟩ := hJ m.val m.property
  let g : H.toSubgroup := ⟨_,hg k hk⟩
  have he : S.action.ρ ν g.val (e v) = e v := by
    exact (LinearMap.congr_fun (e.isIntertwining' g.val) v).symm.trans (congrArg e (hfix g))
  have h := hR.1 ν g.val (e v) k
  rw [he, show k * g.val = C.Q.L.chart.i m.val * (1 : C.Q.L.chart.U).val * k by
    simp [g, ← mul_assoc], (R ν (e v)).property.2, hf, one_smul] at h
  exact h.symm

/-! ## Small collections of representatives -/

variable [CharZero F]

private theorem representatives (hf : PrimitiveFiniteness.{u}) (hX : AdmissibleCharacter X)
    (C : Chart X) : ∃ (J : Type) (S : J → Series.{u} C),
      (∀ H, {i | Visible H (S i).τ}.Finite) ∧
      ∀ P : Series.{u} C, Primitive P.τ → ∃ i,
        Pullback (inducingTrace (M := X) P.action) (inducingTrace (M := X) (S i).action) := by
  let I := twistClass C.d '' {τ : TemperedOmega.{u} C.N | Primitive τ}
  let A := fun H => twistClass C.d '' {τ : TemperedOmega.{u} C.N | Primitive τ ∧ Visible H τ}
  have hA (H) : (A H).Finite := hf C.N C.character C.d C.full H
  have hs (H) : Small.{0} (A H) := by
    let := (hA H).fintype
    exact Small.mk' (Fintype.equivFin (A H))
  have hi : Small.{0} I := by
    apply small_subset (s := ⋃ H, A H)
    rintro _ ⟨τ,hτ,rfl⟩
    obtain ⟨H,hH⟩ := visible_some (τ := τ) hτ.1
    exact Set.mem_iUnion.mpr ⟨H, τ, ⟨hτ,hH⟩, rfl⟩
  obtain ⟨J,⟨e⟩⟩ := hi.equiv_small
  have pick (j : J) : ∃ P : Series.{u} C, Primitive P.τ ∧ twistClass C.d P.τ = (e.symm j).val := by
    obtain ⟨τ,hτ,he⟩ := (e.symm j).property
    have h := twistedInduction.{u,0,0} C.Q C.d τ hX C.full
    obtain ⟨R,hR,_⟩ := h.1
    obtain ⟨P,hP,_⟩ := (h.2 R hR).1
    exact ⟨⟨τ,hτ.1,P,R,hR,hP⟩,hτ,he⟩
  choose S prim hS using pick
  refine ⟨J,S,?_,?_⟩
  · intro H
    let f := fun j => (e.symm j).val
    have hinj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
    apply ((hA H).preimage hinj.injOn).subset
    exact fun j hj => ⟨(S j).τ,⟨prim j,hj⟩,hS j⟩
  intro P hP
  let i : I := ⟨_,P.τ,hP,rfl⟩
  refine ⟨e i, sameClass P _ ?_⟩
  rw [hS, e.symm_apply_apply]
  change P.τ ∈ twistClass C.d P.τ
  have hz (x : C.lattice) : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : C.space →ₗ[ℝ] ℝ)) = _
    simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  exact ⟨0,.refl ℂ _,1,by simp [hz],by simp⟩

private theorem realize (ht : TemperedInduction.{u}) (hX : AdmissibleCharacter X)
    {C : Chart X} (S : Series.{u} C) :
    ∃ D : TemperedInducingFamily.{u} X,
      (∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ X.G),
        (∃ f : T.toGrp ⟶ C.N.G, f ≫ C.Q.L.levi ≫ C.Q.L.incl = i) →
          ∃ f : T.toGrp ⟶ D.N.G, f ≫ D.Q.L.levi ≫ D.Q.L.incl = i) ∧
      (∀ H, (∃ ν, Visible H (D.ambient ν)) → ∃ ν, ∃ τ : TemperedOmega.{u} X,
        Nonempty (τ.π.representation.Equiv (S.action.ρ ν)) ∧ Visible H τ) ∧
      Pullback (inducingTrace (M := X) S.action) (fun ν => (D.ambient ν).trace) := by
  choose τ hτ he using ht hX S
  let D : TemperedInducingFamily.{u} X := {
    N := C.N, character := C.character, Q := C.Q, space := C.space, lattice := C.lattice,
    full := C.full, d := C.d, τ := S.τ, action := S.action, induces := S.induces,
    ambient := τ, realizes := hτ }
  refine ⟨D,fun _ h => h, ?_, 1,0,.id _,.id _,0,fun _ _ => rfl, ?_⟩
  · rintro H ⟨ν,hν⟩
    exact ⟨ν,τ ν,he ν,hν⟩
  intro ν
  change inducingTrace (M := X) S.action ν = (1 : ℂ) • phase (0 : C.lattice) ν • (τ (0 + ν)).trace
  simp [phase,hτ]

/-! ## Descent and the two spans -/

variable {J : Type} (D : J → TemperedInducingFamily.{u} X)

private def Covered {C : Chart X} (S : Series.{u} C) : Prop :=
  ∃ i, Pullback (inducingTrace (M := X) S.action) (fun ν => ((D i).ambient ν).trace)

private theorem descent (hX : AdmissibleCharacter X) (hs : InStages.{u})
    {n : ℕ} (B : Fin n → Chart X)
    (hb : ∀ (C : Chart X) (S : Series.{u} C), ∃ j, ∃ R : Series.{u} (B j),
      Lie.dimension (B j).N.G = Lie.dimension C.N.G ∧
      Pullback (inducingTrace (M := X) S.action) (inducingTrace (M := X) R.action))
    (hp : ∀ j (R : Series.{u} (B j)), Primitive R.τ → Covered D R)
    (C : Chart X) (S : Series.{u} C) : Covered D S := by
  suffices aux : ∀ d : ℕ, ∀ (C : Chart X) (S : Series.{u} C),
      Lie.dimension C.N.G = d → Covered D S from aux _ C S rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro C' S' hd
    obtain ⟨j,R,hd',hr⟩ := hb C' S'
    suffices hR : Covered D R by
      obtain ⟨i,hi⟩ := hR
      exact ⟨i,hr.trans hi⟩
    by_cases h : Primitive R.τ
    · exact hp j R h
    have hex := not_not.mp (fun hn => h ⟨R.irr, hn⟩)
    obtain ⟨E,T,hlt,ht⟩ := hex
    obtain ⟨L,P,hL,hP⟩ := hs hX R T ht
    obtain ⟨i,hi⟩ := ih _ (hlt.trans_eq (hd'.trans hd)) L P hL
    exact ⟨i,hP.trans hi⟩

omit [CharZero F] in
private theorem inSpan {C : Chart X} {S : Series.{u} C} (h : Covered D S) :
    inducingTrace (M := X) S.action ∈ inducedFamilySpan D C.lattice := by
  obtain ⟨j,c,t,p,r,y,hr,he⟩ := h
  have hu : inducingTrace (M := X) S.action = c •
      (fun ν => phase y ν • ((D j).ambient (t + r ν)).trace) := funext he
  rw [hu]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j,t,p,r,y,hr,rfl⟩)

private theorem points (hX : AdmissibleCharacter X) (hi : IdentityInduction.{u})
    (hd : IrreducibleSpan.{u}) (hc : ∀ (C : Chart X) (S : Series.{u} C), Covered D S)
    (τ : TemperedOmega.{u} X) : τ.trace ∈ Submodule.span ℂ
        {x | ∃ j ν, x = ((D j).ambient ν).trace} := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
    {x | ∃ σ : TemperedOmega.{u} X, σ.π.IsIrreducible ∧ x = σ.trace} ≤ _) (hd hX τ)
  rintro _ ⟨σ,hσ,rfl⟩
  obtain ⟨C,S,he⟩ := hi hX σ hσ
  obtain ⟨j,c,t,p,r,y,_,h⟩ := hc C S
  rw [he, h]
  exact Submodule.smul_mem _ c (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j,t + r 0,rfl⟩))

/-- Simultaneous generation from primitive finiteness and the induction and trace inputs. -/
theorem reduction : Reduction.{u} := by
  intro hf hb hs ht hi hd F _ _ _ _ _ X hX
  obtain ⟨n,B,⟨T,i,hT,hB⟩,hb⟩ := hb X hX
  choose J S hfin hp using fun j => representatives hf hX (B j)
  choose A hA hv htr using fun j k => realize ht hX (S j k)
  let D : (Σ j, J j) → TemperedInducingFamily.{u} X := fun l => A l.1 l.2
  have hc : ∀ (C : Chart X) (P : Series.{u} C), Covered D P := by
    refine descent D hX hs B hb ?_
    intro j R hR
    obtain ⟨k,hk⟩ := hp j R hR
    exact ⟨⟨j,k⟩,hk.trans (htr j k)⟩
  refine ⟨_,D,⟨T,i,hT,fun l => hA l.1 l.2 i (hB l.1)⟩,?_,points D hX hi hd hc,?_⟩
  · intro H
    choose U hU using fun j => visible_induced.{u} (B j) H
    have hsmall : (⋃ j, Sigma.mk j '' {k | Visible (U j) (S j k).τ}).Finite :=
      Set.finite_iUnion fun j => (hfin j (U j)).image _
    refine ⟨hsmall.toFinset, ?_⟩
    rintro ⟨j,k⟩ hn ν v hfix
    by_contra hne
    obtain ⟨s,τ,he,hτ⟩ := hv j k H ⟨ν,v,hne,hfix⟩
    exact hn (hsmall.mem_toFinset.mpr (Set.mem_iUnion.mpr
      ⟨j,k,hU j (S j k) s τ he hτ,rfl⟩))
  intro N Q hN E _ _ Λ d hΛ τ hτ R P hR hP
  let C : Chart X := { N := N, character := hN, Q := Q, space := E, lattice := Λ,
                       full := hΛ, d := d }
  exact inSpan D (hc C ⟨τ,hτ,P,R,hR,hP⟩)

end Langlands.Stabilization.Local.WeightedPadic.Generation
