import Langlands.Endoscopy.Cover.AdmissibleCharacterProof
import Langlands.Endoscopy.Cover.GenuineCorrespondence
import Langlands.Endoscopy.TransferFactor.ChiDataCochain

/-! # Ordinary torus parameters attached to ζ-data -/

noncomputable section

open _root_.AlgebraicGeometry Langlands.GroupScheme Filter Topology Multiplicative
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.CoverDatum

open LocalDuality TransferFactor

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  {D : CoverDatum F K T R} {ζ : R → Kˣ → ℂˣ}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {art : Subgroup W → W → Kˣ}

private theorem fix_neg (a : R) : D.weilFix q (D.neg a) = D.weilFix q a := by
  ext u
  change D.act (q u) (D.neg a) = D.neg a ↔ D.act (q u) a = a
  rw [D.commute]
  exact (show Function.Involutive D.neg from D.invol).injective.eq_iff

section Pair

variable [TopologicalSpace K] (hart : D.IsArtinFamily q art) (hζ : D.IsZeta ζ)

private def localZeta (art : Subgroup W → W → Kˣ) (ζ : R → Kˣ → ℂˣ)
    (A : D.WeilChoice q) (a : R) (u : W) : ℂˣ :=
  ζ a (art (D.weilFix q a) (cosetCocycle (D.weilFix q a) {A.v₀ a, A.v₁ a} (A.v₀ a) u))

include hart hζ in
private theorem localZeta_left (A : D.WeilChoice q) {a} (ha : a ∈ A.reps)
    {u v} (hu : u ∈ D.weilFix q a) (hv : v ∈ D.weilPairFix q a) :
    localZeta art ζ A a (u * v) = ζ a (art (D.weilFix q a) u) * localZeta art ζ A a v := by
  let H := D.weilFix q a
  let S := ({A.v₀ a, A.v₁ a} : Set W)
  let t := A.v₀ a
  have ht : t ∈ H := A.v₀_mem a ha
  have hle : H ≤ D.weilPairFix q a := fun _ h => Or.inl h
  have htr : IsRightTransversalIn H (D.weilPairFix q a) S := A.pair_transversal a ha
  have htuv := (D.weilPairFix q a).mul_mem (hle ht)
    ((D.weilPairFix q a).mul_mem (hle hu) hv)
  obtain ⟨hrep, hm⟩ := cosetRep_spec htr ((D.weilPairFix q a).mul_mem (hle ht) hv)
  have hcon := H.mul_mem (H.mul_mem ht hu) (H.inv_mem ht)
  have he : t * (u * v) * (cosetRep H S (t * v))⁻¹ =
      (t * u * t⁻¹) * (t * v * (cosetRep H S (t * v))⁻¹) := by group
  have hr := cosetRep_eq htr htuv hrep (he.symm ▸ H.mul_mem hcon hm)
  change ζ a (art H (t * (u * v) * (cosetRep H S (t * (u * v)))⁻¹)) = _
  have hcon' := hart.conjugate a t u hu
  rw [show D.act (q t) a = a from ht] at hcon'
  have hfix := hart.field a u hu
  have hunit : Units.map (q t : K →* K) (art H u) = art H u := Units.ext (hfix _ ht)
  rw [hr, he, hart.mul a _ hcon _ hm, hζ.map_mul a _ (hart.field a _ hcon) _ (hart.field a _ hm),
    hcon', hunit]
  rfl

include hart in
private theorem localZeta_restrict (A : D.WeilChoice q) {a} (ha : a ∈ A.reps)
    {u} (hu : u ∈ D.weilFix q a) :
    localZeta art ζ A a u = ζ a (art (D.weilFix q a) u) := by
  have ht := A.v₀_mem a ha
  have hm := (D.weilFix q a).mul_mem ht hu
  have hr := cosetRep_eq (A.pair_transversal a ha) (a := A.v₀ a * u) (Or.inl hm)
    (t := A.v₀ a) (by simp) ((D.weilFix q a).mul_mem hm ((D.weilFix q a).inv_mem ht))
  have hcon := hart.conjugate a (A.v₀ a) u hu
  rw [show D.act (q (A.v₀ a)) a = a from ht] at hcon
  unfold localZeta cosetCocycle
  rw [hr, hcon, show Units.map (q (A.v₀ a) : K →* K) (art (D.weilFix q a) u) =
    art (D.weilFix q a) u from Units.ext (hart.field a u hu _ ht)]

include hart hζ in
private theorem localZeta_pair [FiniteDimensional F K] [IsTopologicalGroup W]
    (hcont : D.IsContinuous ζ) (A : D.WeilChoice q) {a} (ha : a ∈ A.reps) :
    D.IsPairParameter q a (localZeta art ζ A a) := by
  let H := D.weilFix q a
  let c := localZeta art ζ A a
  let charOnFix := fun u => ζ a (art H u)
  have hcharOnFix : ContinuousOn charOnFix (H : Set W) :=
    (hcont a).comp (hart.continuous a) (fun u hu => hart.field a u hu)
  have hopen : IsOpen (H : Set W) :=
    (isOpen_discrete {s : K ≃ₐ[F] K | D.act s a = a}).preimage q.continuous
  constructor
  · intro x hx
    have hx' : x * x⁻¹ ∈ H := by rw [mul_inv_cancel]; exact H.one_mem
    have ht : ContinuousAt (fun y => y * x⁻¹) x := continuousAt_id.mul continuousAt_const
    have h := (hcharOnFix.continuousAt (hopen.mem_nhds hx')).comp (f := fun y => y * x⁻¹) ht
    apply ContinuousAt.continuousWithinAt
    apply (h.mul (continuousAt_const (y := c x))).congr_of_eventuallyEq
    filter_upwards [ht.preimage_mem_nhds (hopen.mem_nhds hx')] with y hy
    have he := localZeta_left hart hζ A ha (u := y * x⁻¹) hy hx
    rw [inv_mul_cancel_right] at he
    exact he
  · intro u hu v hv
    by_cases h : u ∈ H
    · rw [ite_eq_left h, localZeta_left hart hζ A ha h hv, localZeta_restrict (ζ := ζ) hart A ha h]
    rw [ite_eq_right h]
    have hneg : D.act (q u) a = D.neg a := Or.resolve_left hu h
    by_cases hv' : v ∈ H
    · have hcon : u * v * u⁻¹ ∈ H := by
        change D.act (q (u * v * u⁻¹)) a = a
        have hui : D.act (q u⁻¹) a = D.neg a := by
          apply (D.act (q u)).injective
          rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel,
            map_one, map_one, D.commute, hneg, D.invol]
          rfl
        simp only [map_mul, Equiv.Perm.mul_apply, hui, D.commute,
          show D.act (q v) a = a from hv', hneg]
        exact D.invol a
      have he := localZeta_left hart hζ A ha hcon hu
      rw [inv_mul_cancel_right] at he
      have hc := hart.conjugate a u v hv'
      rw [hneg, fix_neg] at hc
      have hg := hζ.galois (q u) a _ (hart.field a v hv')
      rw [hneg, ← hc, hζ.neg a _ (hart.field a _ hcon)] at hg
      rw [he, localZeta_restrict (ζ := ζ) hart A ha hv', ← hg, inv_inv, mul_comm]
    · have hneg' : D.act (q v) a = D.neg a := Or.resolve_left hv hv'
      have huv : u * v⁻¹ ∈ H := by
        change D.act (q (u * v⁻¹)) a = a
        have hvi : D.act (q v⁻¹) a = D.neg a := by
          apply (D.act (q v)).injective
          rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel,
            map_one, map_one, D.commute, hneg', D.invol]
          rfl
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, hvi, D.commute, hneg, D.invol]
      have hvv : v * v ∈ H := by
        change D.act (q (v * v)) a = a
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, hneg', D.commute, hneg', D.invol]
      have he := localZeta_left hart hζ A ha huv hv
      have he' := localZeta_left hart hζ A ha huv ((D.weilPairFix q a).mul_mem hv hv)
      rw [inv_mul_cancel_right] at he
      rw [← mul_assoc, inv_mul_cancel_right, localZeta_restrict (ζ := ζ) hart A ha hvv,
        hζ.trivial a ⟨q v, hneg'⟩ _ (hart.transfer a v hneg').1, mul_one] at he'
      rw [he', he, mul_inv_cancel_right]

end Pair

private theorem fieldUnits_moved {a : R} {x : Kˣ} (hx : x ∈ D.fieldUnits a)
    (σ : K ≃ₐ[F] K) : Units.map (σ : K →* K) x ∈ D.fieldUnits (D.act σ a) := by
  intro τ hτ
  have hfix : D.act (σ⁻¹ * τ * σ) a = a := by
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ, map_inv]
    exact Equiv.symm_apply_apply _ _
  have h := congrArg σ (hx _ hfix)
  change τ (σ (x : K)) = σ (x : K)
  exact (σ.apply_symm_apply _).symm.trans h

private theorem act_inv_cancel (σ : K ≃ₐ[F] K) (a : R) : D.act σ⁻¹ (D.act σ a) = a := by
  rw [map_inv]
  exact Equiv.symm_apply_apply _ _

private theorem symmetric_moved {a : R} (σ : K ≃ₐ[F] K) :
    D.Symmetric (D.act σ a) ↔ D.Symmetric a := by
  constructor
  · rintro ⟨τ, ht⟩
    refine ⟨σ⁻¹ * τ * σ, ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, D.commute, act_inv_cancel]
  · rintro ⟨τ, ht⟩
    refine ⟨σ * τ * σ⁻¹, ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, act_inv_cancel, ht, D.commute]

private theorem orbitMap_moved {a : R} {x : Kˣ} (hx : x ∈ D.fieldUnits a)
    (σ : K ≃ₐ[F] K) : D.orbitMap (D.act σ a) (Units.map (σ : K →* K) x) =
      Units.map (σ : K →* K) (D.orbitMap a x) := by
  by_cases h : D.Symmetric a
  · have h' := (symmetric_moved σ).mpr h
    have hfix : D.act (h.choose⁻¹ * σ⁻¹ * h'.choose * σ) a = a := by
      rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, h'.choose_spec, D.commute, act_inv_cancel]
      exact (congrArg (D.act h.choose⁻¹) h.choose_spec.symm).trans (act_inv_cancel _ _)
    have he := congrArg (σ * h.choose) (hx _ hfix)
    rw [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right,
      mul_inv_cancel, one_mul] at he
    rw [orbitMap, dite_eq_left h', orbitMap, dite_eq_left h, MonoidHom.div_apply,
      MonoidHom.div_apply, map_div, MonoidHom.id_apply, MonoidHom.id_apply]
    exact congrArg (fun y => Units.map (σ : K →* K) x / y) (Units.ext he)
  · have h' := mt (symmetric_moved (D := D) (a := a) σ).mp h
    simp only [orbitMap, dite_eq_right h, dite_eq_right h', MonoidHom.id_apply]

private theorem moved_coordinate (hζ : D.IsZeta ζ) {a b : R}
    (h : D.signedRel.r a b) (t : Lie.AffinePoints T.toGrp F) {x : Kˣ}
    (hx : x ∈ D.fieldUnits a) (ht : D.orbitMap a x = D.value a t) :
    ∃ y : D.fieldUnits b, D.orbitMap b y.val = D.value b t ∧ ζ b y.val = ζ a x := by
  by_cases hd : ∃ σ, D.act σ a = b
  · obtain ⟨σ, rfl⟩ := hd
    refine ⟨⟨_, fieldUnits_moved hx σ⟩, ?_, hζ.galois σ a x hx⟩
    rw [orbitMap_moved hx, ht]
    exact Units.ext (D.value_galois a t σ).symm
  obtain ⟨σ, hs | hs⟩ := h
  · exact (hd ⟨σ, hs⟩).elim
  have ha : ¬ D.Symmetric a := by
    rintro ⟨τ, hτ⟩
    exact hd ⟨σ * τ, by rw [map_mul, Equiv.Perm.mul_apply, hτ, D.commute, hs, D.invol]⟩
  have hb : ¬ D.Symmetric b := by
    rintro ⟨τ, hτ⟩
    exact hd ⟨τ * σ, by rw [map_mul, Equiv.Perm.mul_apply, hs, D.commute, hτ, D.invol]⟩
  rw [orbitMap, dite_eq_right ha, MonoidHom.id_apply] at ht
  subst x
  let y := D.value b t
  have hy : y ∈ D.fieldUnits b := D.value_mem_fieldUnits b t
  refine ⟨⟨y, hy⟩, ?_, ?_⟩
  · rw [orbitMap, dite_eq_right hb]; rfl
  have hv : Units.map (σ : K →* K) (D.value a t) = y⁻¹ := by
    have hg : Units.map (σ : K →* K) (D.value a t) = D.value (D.act σ a) t :=
      Units.ext (D.value_galois a t σ).symm
    rw [hg, hs]
    change pointValues F K T t (.ofAdd (D.label (D.neg b))) = _
    rw [D.negative, ofAdd_neg, map_inv]
    rfl
  have hval := hζ.galois σ a _ (D.value_mem_fieldUnits a t)
  rw [hs, hv, hζ.neg b _ ((D.fieldUnits b).inv_mem hy)] at hval
  have hi : (ζ b y⁻¹)⁻¹ = ζ b y := by
    rw [inv_eq_iff_mul_eq_one, ← hζ.map_mul b _ ((D.fieldUnits b).inv_mem hy) _ hy,
      inv_mul_cancel, hζ.toIsCharacterFamily.one]
  exact hi.symm.trans hval

private theorem orbit_iff (hsurj : Function.Surjective q) (a b : R) :
    Quotient.mk D.signedRel a = Quotient.mk D.signedRel b ↔
      ∃ w, b = D.act (q w) a ∨ b = D.neg (D.act (q w) a) := by
  constructor
  · intro h
    obtain ⟨σ, hs⟩ := Quotient.exact h
    obtain ⟨w, rfl⟩ := hsurj σ
    refine ⟨w, ?_⟩
    rcases hs with hs | hs
    · exact Or.inl hs.symm
    · exact Or.inr (by rw [hs, D.invol])
  · rintro ⟨w, rfl | rfl⟩
    · exact Quotient.sound ⟨q w, Or.inl rfl⟩
    · exact Quotient.sound ⟨q w, Or.inr (D.invol _).symm⟩

variable [TopologicalSpace F] [TopologicalSpace K]
  {L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}

/-- Induction on the pair stabilizers gives the ordinary parameter and the
signed-orbit character for every choice of representatives. -/
theorem zetaCompatibility [FiniteDimensional F K] [IsTopologicalGroup W]
    (hsurj : Function.Surjective q) (hart : D.IsArtinFamily q art)
    (hI : D.IsInductionCompatible q art L) : D.ZetaCompatibility q art L := by
  intro ζ hζ hcont A
  let f : ∀ a, D.fieldUnits a →ₜ* ℂˣ := fun a => {
    toFun := fun x => ζ a x.val
    map_one' := hζ.toIsCharacterFamily.one a
    map_mul' := fun x y => hζ.map_mul a _ x.property _ y.property
    continuous_toFun := continuousOn_iff_continuous_domRestrict.mp (hcont a) }
  have h := fun a (ha : a ∈ A.reps) =>
    hI a (localZeta art ζ A a) (localZeta_pair hart hζ hcont A ha) (f a)
      (fun v hv => ⟨⟨_, hart.field a v hv⟩, rfl, localZeta_restrict (ζ := ζ) hart A ha hv⟩)
      (fun hs x hx => hζ.trivial a hs _ hx) (A.trans a) (A.transversal a ha)
  choose! z hz hv using h
  refine ⟨∏ a ∈ A.reps, z a, ?_, ?_⟩
  · intro w
    apply (AnalyticDual.character _).injective
    unfold WeilChoice.product
    rw [MulEquiv.apply_symm_apply]
    let ev : ordinaryCocycles (torusAction F K T) q →* AnalyticDual (torusAction F K T) :=
      ⟨⟨fun c => c.val w, rfl⟩, fun _ _ => rfl⟩
    change AnalyticDual.character _ (ev (∏ a ∈ A.reps, z a)) = _
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun a ha => hz a ha w
  · intro x
    let ev : (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ) →* ℂˣ :=
      ⟨⟨fun c => c (D.forgetLift x), rfl⟩, fun _ _ => rfl⟩
    change ev (L (∏ a ∈ A.reps, z a)) = _
    rw [map_prod, map_prod, orbitProduct]
    refine Finset.prod_bij (fun a _ => Quotient.mk D.signedRel a) ?_ ?_ ?_ ?_
    · intro a _
      simp [orbitFinset]
    · intro a ha b hb hab
      exact (A.orbit b).unique ⟨ha, (orbit_iff hsurj a b).mp hab⟩
        ⟨hb, (orbit_iff (D := D) hsurj b b).mp rfl⟩
    · intro O _
      obtain ⟨a, ⟨ha, hab⟩, _⟩ := A.orbit O.out
      exact ⟨a, ha, ((orbit_iff (D := D) hsurj a O.out).mpr hab).trans O.out_eq⟩
    · intro a ha
      let O := Quotient.mk D.signedRel a
      have hrel : D.signedRel.r O.out a := Quotient.exact O.out_eq
      obtain ⟨y, hy, he⟩ := moved_coordinate hζ hrel (D.forgetLift x) (x.property O).1 (x.property O).2
      exact (hv a ha (D.forgetLift x) y hy).trans he

end Langlands.Endoscopy.Cover.CoverDatum
