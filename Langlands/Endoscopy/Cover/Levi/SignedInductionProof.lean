import Langlands.Endoscopy.Cover.Levi.StabilizerArtin
import Langlands.Endoscopy.Cover.Levi.ReductionOrbits
import Langlands.Endoscopy.Cover.ChiParameterProof
import Langlands.Endoscopy.Cover.TorusFunctor
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport
import Langlands.GroupScheme.Torus.GaloisLatticeRealizationProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Mathlib.GroupTheory.Complement

/-! # The signed Shapiro formula from cocharacter normalization -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor TorusPointsTensorGalois

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SignedInduction

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T J : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  {D : CoverDatum F K T R} {a : R}

local notation "X" => characterLattice.galoisRepresentation F K
local notation "Y" => torusAction F K

section Orbit

/-- Realize the span of a single orbit, keeping its embedding in the ambient lattice. -/
private theorem cyclic [FiniteDimensional F K] [IsGalois F K]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Representation ℤ Gal(K/F) M) (b : M) :
    ∃ (J : CommGroupScheme (Spec (CommRingCat.of F))) (β : splitCharacters F K J)
      (e : splitCharacters F K J →ₗ[ℤ] M),
      IsSplitTorus (baseChanged F K J).toGrp ∧ Function.Injective e ∧ e β = b ∧
      (∀ g χ, e (X J g χ) = ρ g (e χ)) ∧
      ∀ χ, χ ∈ Submodule.span ℤ (Set.range fun g => X J g β) := by
  let N := Submodule.span ℤ (Set.range fun g => ρ g b)
  have stable (g : Gal(K/F)) (x : M) (hx : x ∈ N) : ρ g x ∈ N := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * s, by simp⟩
    | zero => rw [map_zero]; exact N.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact N.add_mem h k
    | smul n _ _ h => rw [map_smul]; exact N.smul_mem n h
  let τ : Representation ℤ Gal(K/F) N := {
    toFun := fun g => (ρ g).restrict (stable g)
    map_one' := LinearMap.ext fun x => Subtype.ext (by change ρ 1 x.val = x.val; simp)
    map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by
      change ρ (g * h) x.val = ρ g (ρ h x.val)
      rw [map_mul]; rfl) }
  obtain ⟨J, d, hs, hd⟩ := torusGaloisLatticeRealization F K N τ
  let b' : N := ⟨b, Submodule.subset_span ⟨1, by simp⟩⟩
  let e := N.subtype.comp d.symm.toIntLinearEquiv.toLinearMap
  refine ⟨J, d b', e, hs, Subtype.val_injective.comp d.symm.injective,
    congrArg Subtype.val (d.symm_apply_apply b'), ?_, ?_⟩
  · intro g χ
    obtain ⟨x, rfl⟩ := d.surjective χ
    rw [← hd]
    change (d.symm (d (τ g x))).val = ρ g (d.symm (d x)).val
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]; rfl
  · intro χ
    obtain ⟨⟨x, hx⟩, rfl⟩ := d.surjective χ
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact Submodule.subset_span ⟨s, (hd s b').symm⟩
    | zero => change d 0 ∈ _; simp
    | add x y hx hy h k =>
      change d (⟨x, hx⟩ + ⟨y, hy⟩) ∈ _
      rw [map_add]; exact Submodule.add_mem _ h k
    | smul n x hx h =>
      change d (n • (⟨x, hx⟩ : N)) ∈ _
      rw [map_zsmul]; exact Submodule.smul_mem _ n h

/-- The signed indicator is an additional coordinate independent of label multiplicities. -/
private def weight (D : CoverDatum F K T R) (a : R) (g : Gal(K/F)) : ℤ :=
  (if D.act g a = a then 1 else 0) - (if D.act g a = D.neg a then 1 else 0)

private def ambient (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    Representation ℤ Gal(K/F) (splitCharacters F K T × (Gal(K/F) → ℤ)) where
  toFun g := {
    toFun := fun x => (characterLattice.galoisRepresentation F K T g x.1, fun s => x.2 (g⁻¹ * s))
    map_add' := fun x y => Prod.ext (map_add _ _ _) rfl
    map_smul' := fun n x => Prod.ext (by simp) rfl }
  map_one' := LinearMap.ext fun x => Prod.ext (by simp) (funext fun s => by simp)
  map_mul' g h := LinearMap.ext fun x => Prod.ext (by simp) (funext fun s => by simp [mul_assoc])

private theorem weight_right (g s : Gal(K/F)) (hs : D.act s a = a) :
    weight D a (g * s) = weight D a g := by
  simp [weight, hs]

private theorem weight_translate (D : CoverDatum F K T R) (a : R) (g s : Gal(K/F)) :
    weight D a (g⁻¹ * s) = (if D.act s a = D.act g a then 1 else 0) -
      (if D.act s a = D.neg (D.act g a) then 1 else 0) := by
  have h (b : R) : D.act (g⁻¹ * s) a = b ↔ D.act s a = D.act g b := by
    rw [← (D.act g).injective.eq_iff, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
  simp only [weight, h, D.commute]

/-- A generating orbit of characters separates rational points already at one index. -/
private theorem point_ext (hs : IsSplitTorus (baseChanged F K J).toGrp)
    (β : splitCharacters F K J) (hgen : ∀ χ, χ ∈ Submodule.span ℤ (Set.range fun g => X J g β))
    (t t' : Lie.AffinePoints J.toGrp F)
    (h : pointValues F K J t (ofAdd β) = pointValues F K J t' (ofAdd β)) : t = t' := by
  have htor : IsTorus J.toGrp := ⟨K, inferInstance, inferInstance, hs⟩
  have : IsAffine J.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ htor
  apply GaloisPoint.extend_injective F K J.toGrp
  suffices he : rationalBaseChangePoint F K J t = rationalBaseChangePoint F K J t' by
    exact (Lie.affineBaseChangeEquiv F K J.toGrp K).symm.injective he
  apply EquivariantCharacterValueDescent.eq_of_characterValue_eq (k := F) (L := K) (T := J) hs
  intro χ
  change pointValues F K J t (ofAdd χ) = pointValues F K J t' (ofAdd χ)
  have hx := hgen χ
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    apply Units.ext
    exact (isRationalPoint_pointValues F K J t g β).trans
      ((congrArg (fun z : Kˣ => g (z : K)) h).trans (isRationalPoint_pointValues F K J t' g β).symm)
  | zero => simp
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, map_mul, hx, hy]
  | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, map_zpow, hx]

/-- The orbit torus, the morphism from `T` and the cocharacter dual to the chosen index. -/
private theorem orbit [FiniteDimensional F K] [IsGalois F K]
    (hs : IsSplitTorus (baseChanged F K T).toGrp)
    (D : CoverDatum F K T R) (a : R) :
    ∃ (J : CommGroupScheme (Spec (CommRingCat.of F))) (p : T ⟶ J)
      (β : splitCharacters F K J) (ν : cocharacterLattice (baseChanged F K J)),
      IsSplitTorus (baseChanged F K J).toGrp ∧
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ β = D.label a ∧
      (∀ g, D.act g a = a → X J g β = β) ∧
      (∀ g, D.act g a = D.neg a → X J g β = -β) ∧
      (∀ g, D.act g a = a → Y J g ν = ν) ∧
      (∀ g, latticePairing _ β (Y J g ν) = weight D a g) ∧
      (∀ t t', pointValues F K J t (ofAdd β) = pointValues F K J t' (ofAdd β) → t = t') := by
  let : Module.Free ℤ (splitCharacters F K T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hs).1
  let : Module.Finite ℤ (splitCharacters F K T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hs).2
  obtain ⟨J, β, e, hj, hi, he, hg, hgen⟩ := cyclic (ambient F K T) (D.label a, weight D a)
  let π := (LinearMap.fst ℤ (splitCharacters F K T) (Gal(K/F) → ℤ)).comp e
  obtain ⟨p, hp, -⟩ := hj.existsUnique_hom_of_equivariant_characterMap (T := T) π.toAddMonoidHom
    (fun s χ => congrArg Prod.fst (hg s χ))
  let ev := (LinearMap.proj (1 : Gal(K/F))).comp
    ((LinearMap.snd ℤ (splitCharacters F K T) (Gal(K/F) → ℤ)).comp e)
  obtain ⟨ν, hν⟩ := hj.isPerfPair_latticePairing.bijective_right.surjective ev
  have hpair (χ : splitCharacters F K J) (s : Gal(K/F)) :
      latticePairing _ χ (Y J s ν) = (e χ).2 s := by
    rw [latticePairing_galoisRepresentation_right]
    refine (LinearMap.congr_fun hν (X J s⁻¹ χ)).trans ?_
    change (e (X J s⁻¹ χ)).2 1 = _
    rw [hg]
    change (e χ).2 ((s⁻¹)⁻¹ * 1) = _
    rw [inv_inv, mul_one]
  refine ⟨J, p, β, ν, hj, (hp β).trans (congrArg Prod.fst he), ?_, ?_, ?_,
    fun g => (hpair β g).trans (by rw [he]), point_ext hj β hgen⟩
  · intro g h
    apply hi
    rw [hg, he]
    refine Prod.ext ((D.galois g a).symm.trans (congrArg D.label h)) (funext fun s => ?_)
    change weight D a (g⁻¹ * s) = weight D a s
    rw [weight_translate, h]; rfl
  · intro g h
    apply hi
    rw [hg, map_neg, he]
    refine Prod.ext ((D.galois g a).symm.trans ((congrArg D.label h).trans (D.negative a)))
      (funext fun s => ?_)
    change weight D a (g⁻¹ * s) = -weight D a s
    rw [weight_translate, h, D.invol, weight, neg_sub]
  · intro g h
    apply hj.isPerfPair_latticePairing.bijective_right.injective
    apply LinearMap.ext
    intro χ
    change latticePairing _ χ (Y J g ν) = latticePairing _ χ ν
    rw [hpair]
    refine Eq.trans ?_ (LinearMap.congr_fun hν χ).symm
    change (e χ).2 g = (e χ).2 1
    have hx := hgen χ
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rw [hg, he]
      change weight D a (s⁻¹ * g) = weight D a (s⁻¹ * 1)
      rw [mul_one, weight_right _ _ h]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul n x _ hx => simp [hx]

end Orbit

private theorem transversal {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    ∃ U : Finset G, ∀ g, ∃! s, s ∈ U ∧ s⁻¹ * g ∈ H := by
  obtain ⟨S, hS, -⟩ := H.exists_isComplement_left 1
  refine ⟨(Set.toFinite S).toFinset, fun g => ?_⟩
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨s, hs, hu⟩ := Subgroup.isComplement_iff_existsUnique_inv_mul_mem.mp hS g
  exact ⟨s, ⟨s.property, hs⟩, fun t ht => congrArg Subtype.val (hu ⟨t, ht.1⟩ ht.2)⟩

/-- A single index selects one factor of the cocharacter norm. -/
private theorem select (x : D.fieldUnits a) (U : Finset Gal(K/F))
    (hU : ∀ g, ∃! s, s ∈ U ∧ s⁻¹ * g ∈ D.indexFix a) (g : Gal(K/F)) :
    ∏ s ∈ U, Units.map (s : K →* K) x.val ^ (if D.act s a = D.act g a then (1 : ℤ) else 0) =
      Units.map (g : K →* K) x.val := by
  have h (s : Gal(K/F)) : s⁻¹ * g ∈ D.indexFix a ↔ D.act s a = D.act g a := by
    change D.act (s⁻¹ * g) a = a ↔ _
    rw [← (D.act s).injective.eq_iff, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left,
      eq_comm]
  obtain ⟨s, ⟨hs, hg⟩, hu⟩ := hU g
  rw [Finset.prod_eq_single_of_mem s hs]
  · rw [ite_eq_left ((h s).mp hg), zpow_one]
    have hx := congrArg s (x.property (s⁻¹ * g) hg)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at hx
    exact Units.ext hx.symm
  · intro t ht hne
    rw [ite_eq_right (fun he => hne (hu t ⟨ht, (h t).mpr he⟩)), zpow_zero]

private theorem orbit_product (x : D.fieldUnits a) (U : Finset Gal(K/F))
    (hU : ∀ g, ∃! s, s ∈ U ∧ s⁻¹ * g ∈ D.indexFix a) :
    ∏ s ∈ U, Units.map (s : K →* K) x.val ^ weight D a s = D.orbitMap a x.val := by
  have hpos := select x U hU 1
  simp only [map_one, Equiv.Perm.one_apply] at hpos
  have hpos' : ∏ s ∈ U, Units.map (s : K →* K) x.val ^
      (if D.act s a = a then (1 : ℤ) else 0) = x.val := hpos
  simp only [weight, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hpos']
  by_cases h : D.Symmetric a
  · have hneg := select x U hU h.choose
    rw [h.choose_spec] at hneg
    rw [hneg, CoverDatum.orbitMap, dite_eq_left h, MonoidHom.div_apply, MonoidHom.id_apply,
      div_eq_mul_inv]
  · have hn (s) : D.act s a ≠ D.neg a := fun e => h ⟨s, e⟩
    simp only [hn, ite_false, zpow_zero, Finset.prod_const_one, inv_one, mul_one,
      CoverDatum.orbitMap, dite_eq_right h, MonoidHom.id_apply]

variable {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* Gal(K/F)}
  {c : W → ℂˣ} {S : Finset W}

/-- Shapiro induction with the inversion action on the coordinate of a pair. -/
private theorem shapiro [FiniteDimensional F K] [IsTopologicalGroup W]
    (hc : D.IsPairParameter q a c)
    (hS : IsRightTransversalIn (D.weilPairFix q a) Set.univ S)
    (β : splitCharacters F K J) (hp : ∀ g, D.act g a = a → X J g β = β)
    (hn : ∀ g, D.act g a = D.neg a → X J g β = -β) :
    ∃ z : ordinaryCocycles (Y J) q, ∀ w, AnalyticDual.character _ (z.val w) =
      ∏ t ∈ S, tensorPoint (latticePairing _) (c (cosetCocycle (D.weilPairFix q a) S t w))
        (X J (q t)⁻¹ β) := by
  let H := D.weilPairFix q a
  let u := cosetCocycle H (S : Set W)
  let A := fun (t w : W) => tensorPoint (latticePairing _) (c (u t w)) (X J (q t)⁻¹ β)
  let P := fun w => ∏ t ∈ S, A t w
  let z := fun w => (AnalyticDual.character (Y J)).symm (P w)
  have hz (w) : AnalyticDual.character _ (z w) = P w := MulEquiv.apply_symm_apply _ _
  have cont : Continuous z := by
    apply ChiParameterProof.continuous_analyticDual
    intro m
    simp only [hz, P, A, MonoidHom.finsetProd_apply, tensorPoint_apply, toAdd_ofAdd]
    refine continuous_finsetProd _ fun t _ => Continuous.zpow ?_ _
    exact hc.1.comp_continuous (ChiParameterProof.continuous_cosetCocycle
      (ChiParameterProof.isOpen_weilPairFix (D := D) (q := q) a) S t) (cosetCocycle_mem hS t)
  refine ⟨⟨⟨z, cont⟩, ?_⟩, hz⟩
  intro w w'
  apply (AnalyticDual.character (Y J)).injective
  change AnalyticDual.character _ (z (w * w')) = AnalyticDual.character _ (z w * (q w • z w'))
  rw [map_mul, hz, hz]
  change P (w * w') = P w *
    TransferFactor.dualAct q.toMonoidHom (Y J) w (AnalyticDual.character _ (z w'))
  rw [hz]
  unfold P
  rw [dualAct_prod,
    ← prod_cosetRep_mul hS w (fun t => TransferFactor.dualAct q.toMonoidHom (Y J) w (A t w')),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  let r := cosetRep H S (t * w)
  have hu : u t w ∈ H := cosetCocycle_mem hS t w
  have hr : q w * (q r)⁻¹ = (q t)⁻¹ * q (u t w) := by
    change q w * (q r)⁻¹ = (q t)⁻¹ * q (t * w * r⁻¹)
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  have hact : X J (q w) (X J (q r)⁻¹ β) = X J (q t)⁻¹ (X J (q (u t w)) β) := by
    rw [← Module.End.mul_apply, ← map_mul, hr, map_mul, Module.End.mul_apply]
  have hm : c (u t (w * w')) = c (u t w) *
      (if u t w ∈ D.weilFix q a then c (u r w') else (c (u r w'))⁻¹) :=
    (congrArg c (cosetCocycle_mul hS t w w')).trans (hc.2 _ hu _ (cosetCocycle_mem hS r w'))
  change A t (w * w') = A t w * TransferFactor.dualAct q.toMonoidHom (Y J) w (A r w')
  unfold A
  rw [hm, tensorPoint_mul, dualAct_tensorPoint _ _ (X J) (Y J)
    (latticePairing_galoisRepresentation F K J), show q.toMonoidHom w = q w from rfl, hact]
  by_cases h : u t w ∈ D.weilFix q a
  · rw [ite_eq_left h, hp _ h]
  · rw [ite_eq_right h, hn _ (Or.resolve_left hu h), map_neg, tensorPoint_inv]

/-- Conjugation and the exponent change sign together. -/
private theorem conjugate (hc : D.IsPairParameter q a c) {v t : W}
    (hv : v ∈ D.weilFix q a) (ht : t ∈ D.weilPairFix q a) :
    c (t * v * t⁻¹) ^ weight D a (q t) = c v := by
  let H := D.weilPairFix q a
  have hv' : v ∈ H := Or.inl hv
  have ht' : t⁻¹ ∈ H := H.inv_mem ht
  have h1 : c 1 = 1 := by
    have h := hc.2 1 H.one_mem 1 H.one_mem
    rw [one_mul, ite_eq_left (D.weilFix q a).one_mem] at h
    exact mul_left_cancel (h.symm.trans (mul_one (c 1)).symm)
  have hi := hc.2 _ ht _ ht'
  rw [mul_inv_cancel, h1] at hi
  rw [mul_assoc, hc.2 _ ht _ (H.mul_mem hv' ht'), hc.2 _ hv' _ ht', ite_eq_left hv]
  by_cases h : t ∈ D.weilFix q a
  · have he : weight D a (q t) = 1 := by
      simp [weight, show D.act (q t) a = a from h, (D.free a).symm]
    rw [ite_eq_left h] at hi ⊢
    rw [he, zpow_one, mul_left_comm, ← hi, mul_one]
  · have he : weight D a (q t) = -1 := by
      simp [weight, show D.act (q t) a = D.neg a from Or.resolve_left ht h, D.free a]
    rw [ite_eq_right h] at hi ⊢
    rw [he, mul_inv (c v), mul_left_comm, ← hi, mul_one, zpow_neg_one, inv_inv]

private theorem evaluate (hc : D.IsPairParameter q a c)
    (hS : IsRightTransversalIn (D.weilPairFix q a) Set.univ S)
    {β : splitCharacters F K J} {ν : cocharacterLattice (baseChanged F K J)}
    (hpair : ∀ g, latticePairing _ β (Y J g ν) = weight D a g)
    (z : ordinaryCocycles (Y J) q)
    (hz : ∀ w, AnalyticDual.character _ (z.val w) =
      ∏ t ∈ S, tensorPoint (latticePairing _) (c (cosetCocycle (D.weilPairFix q a) S t w))
        (X J (q t)⁻¹ β)) (v : W) (hv : v ∈ D.weilFix q a) :
    AnalyticDual.character _ (z.val v) (ofAdd ν) = c v := by
  let H := D.weilPairFix q a
  obtain ⟨t, ⟨ht, hti⟩, hu⟩ := hS.2 1 (Set.mem_univ _)
  rw [one_mul] at hti
  have h : t ∈ H := H.inv_mem_iff.mp hti
  have hrep := cosetRep_eq hS (Set.mem_univ (t * v)) ht
    (H.mul_mem (H.mul_mem h (show v ∈ H from Or.inl hv)) hti)
  simp only [hz, MonoidHom.finsetProd_apply, tensorPoint_apply, toAdd_ofAdd,
    ← latticePairing_galoisRepresentation_right, hpair]
  rw [Finset.prod_eq_single_of_mem t (Finset.mem_coe.mp ht)]
  · unfold cosetCocycle
    rw [hrep]
    exact conjugate hc hv h
  · intro s hs hne
    have hn : s ∉ H := fun hm => hne (hu s ⟨hs, by rw [one_mul]; exact H.inv_mem hm⟩)
    have hp : D.act (q s) a ≠ a := fun he => hn (Or.inl he)
    have hm : D.act (q s) a ≠ D.neg a := fun he => hn (Or.inr he)
    simp [weight, hp, hm]

/-- Pulling the orbit cocycle back amounts to replacing each translate of the
orbit generator by the corresponding label. -/
private theorem pull (p : T ⟶ J) {β : splitCharacters F K J}
    (hp : (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ β = D.label a)
    (z : ordinaryCocycles (Y J) q)
    (hz : ∀ w, AnalyticDual.character _ (z.val w) =
      ∏ t ∈ S, tensorPoint (latticePairing _) (c (cosetCocycle (D.weilPairFix q a) S t w))
        (X J (q t)⁻¹ β)) (w : W) :
    AnalyticDual.character _ ((ordinaryPull (torusLatticeHom F K p) q z).val w) =
      ∏ t ∈ S, tensorPoint (latticePairing _) (c (cosetCocycle (D.weilPairFix q a) S t w))
        (D.label (D.act (q t)⁻¹ a)) := by
  apply MonoidHom.ext
  intro m
  change AnalyticDual.character _ (z.val w) (ofAdd (torusLatticeHom F K p m.toAdd)) = _
  rw [hz, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [tensorPoint_apply, tensorPoint_apply, toAdd_ofAdd, D.galois, ← hp,
    characterLattice.galoisRepresentation_precompose, latticePairing_apply, latticePairing_apply,
    ← Category.assoc]
  rfl

end SignedInduction

open SignedInduction in
/-- The ordinary cocharacter test and naturality imply the signed induction formula
of Kaletha, Lemma 3.4.4, for each right transversal. -/
theorem signedInduction : SignedInductionStatement.{u, v, w} := by
  intro F K _ _ _ _ _ _ _ W _ _ _ q art L _ hsurj hL hnorm T hT hs R _ D a c hc f hf _ S hS
  obtain ⟨J, p, β, ν, hj, hp, hpos, hneg, hfix, hpair, hext⟩ := orbit hs D a
  have hJ : IsTorus J.toGrp := ⟨K, inferInstance, inferInstance, hj⟩
  obtain ⟨z, hz⟩ := shapiro hc hS β hpos hneg
  refine ⟨ordinaryPull (torusLatticeHom F K p) q z, pull p hp z hz, ?_⟩
  intro t x ht
  let H := D.indexFix a
  obtain ⟨v, hv, hx⟩ := hsurj H x.val (fun s h => x.property s h)
  obtain ⟨y, hy, hfy⟩ := hf v hv
  have hyx : y = x := Subtype.ext (hy.trans hx)
  obtain ⟨r, hr, hzv⟩ := hnorm H v hv J hJ hj ν hfix
  obtain ⟨U, hU⟩ := transversal H
  have he : TorusLLC.pointsHom p t = r := by
    apply hext
    change pointValues F K J (pointImage p t) (ofAdd β) = _
    rw [pointValues_pointImage, hp, hr β U hU, hx]
    simp only [hpair]
    exact ht.symm.trans (orbit_product x U hU).symm
  refine (hL.natural T J hT hJ hs hj p z (ordinaryPull (torusLatticeHom F K p) q z)
    (fun _ => rfl) t).trans ?_
  refine (congrArg (fun y : Lie.AffinePoints J.toGrp F => L J hJ hj z y) he).trans ?_
  rw [hzv, evaluate hc hS hpair z hz v hv, hfy, hyx]

end Langlands.Endoscopy.Cover
