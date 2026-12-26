import Langlands.Stabilization.Descent.NormParameters
import Langlands.GroupScheme.Rational.SteinbergCyclicGauge
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.InnerAutomorphismHom
import Mathlib.Algebra.Polynomial.Roots

/-! # Finite fibres on the endoscopic torus by taking a power -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy.SimultaneousTransfer FiniteOrderStableTorusReduction

universe u

namespace NormParameters

variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}

private theorem finite_roots (ht : IsSplitTorus T.toGrp) {n : ℕ} (hn : 0 < n)
    (t : rationalPoints T.toGrp) : {s : rationalPoints T.toGrp | s ^ n = t}.Finite := by
  classical
  obtain ⟨J, hJ, ⟨e⟩⟩ := ht
  let E : rationalPoints T.toGrp ≃* (J → Kˣ) :=
    (rationalPoints.mapEquiv e).trans ((splitTorus.pointsEquiv J _).trans
      (MulEquiv.piCongrRight fun _ => Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv))
  let roots (j : J) := Polynomial.nthRootsFinset n (E t j : K)
  apply Set.Finite.of_injOn (f := fun s j => (E s j : K)) _ _
    (Set.Finite.pi' (fun j => (roots j).finite_toSet))
  · intro s hs j
    change s ^ n = t at hs
    apply (Polynomial.mem_nthRootsFinset hn _).mpr
    rw [← Units.val_pow_eq_pow_val, ← Pi.pow_apply, ← map_pow, hs]
  · exact fun _ _ _ _ h => E.injective (funext fun j => Units.ext (congrFun h j))

-- The centralizer adjustment is the one in `SimultaneousTransfer.NormClass`.
/-- Conjugate points in a maximal torus are conjugate by its normalizer.
The adjustment takes place in the neutral component of the second centralizer. -/
private theorem normalizer_conjugator [CharZero K] [IsAlgClosed K]
    [IsAffineHom H.X.hom] [Smooth H.X.hom] {i : T.toGrp ⟶ H} (hi : IsMaximalTorus i)
    (a b : rationalPoints T.toGrp) (g : rationalPoints H)
    (hg : g * rationalPoints.map i a * g⁻¹ = rationalPoints.map i b) :
    ∃ n ∈ normalizerPoints i, n * rationalPoints.map i a * n⁻¹ = rationalPoints.map i b := by
  let s := rationalPoints.map i b
  obtain ⟨C, c, hc, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable (H.innerIso s).hom
  have : IsAffineHom C.X.hom := hclosed.isAffineHom
  have : LocallyOfFiniteType C.X.hom := hclosed.locallyOfFiniteType
  have : Smooth C.X.hom := affineCartierSmooth K C inferInstance inferInstance
  let j := identityComponentι C ≫ c
  have hj : IsClosedSubgroup j :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hclosed
  have : ConnectedSpace T.toGrp.X.left := hi.1.connectedSpace
  -- Each maximal torus through s factors as a maximal torus of C⁰.
  have factor (k : T.toGrp ⟶ H) (hk : IsMaximalTorus k) (t : rationalPoints T.toGrp)
      (ht : t ≫ k.hom.hom = s) :
      ∃ f : T.toGrp ⟶ identityComponent C, f ≫ j = k ∧ IsMaximalTorus f := by
    have hfix : k ≫ (H.innerIso s).hom = k := by
      rw [← ht, ← innerIso_hom_comp, innerIso_hom_eq_id_of_comm, Category.id_comp]
    let l := hc.liftOfLE k ((range_le_endomorphismFixedSubgroup_iff _ k).mpr hfix)
    have hl : IdentityComponent.factor C l ≫ j = k := by
      unfold j
      rw [← Category.assoc, IdentityComponent.factor_identityComponentι]
      exact hc.liftOfLE_comp _ _
    exact ⟨_, hl, IsMaximalTorus.of_comp hj (by rwa [hl])⟩
  obtain ⟨f, hf, hfmax⟩ := factor _ (hi.comp_iso (H.innerIso g)) a (by
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_base]
    exact hg)
  obtain ⟨l, hl, hlmax⟩ := factor i hi b rfl
  obtain ⟨p, σ, hp⟩ := maximalTorusConjugacy K (identityComponent C) T T f l hfmax hlmax
  let m := p ≫ j.hom.hom
  refine ⟨m * g, ⟨σ, ?_⟩, ?_⟩
  · change i ≫ (H.innerIso (m * g)).hom = CommGroupScheme.groupHom σ.hom ≫ i
    rw [innerIso_mul_hom, ← Category.assoc, ← hf, Category.assoc,
      ← innerIso_hom_comp, ← Category.assoc, hp, Category.assoc, hl]
  · have hfix : c ≫ (H.innerIso s).hom = c :=
      (range_le_endomorphismFixedSubgroup_iff _ c).mp (le_of_eq hc.2)
    have hm : m ≫ (H.innerIso s).hom.hom.hom = m := by
      simp only [m, j, Grp.comp_hom_hom, Category.assoc]
      rw [← Grp.comp_hom_hom, hfix]
    rw [comp_innerIso_hom, constantPoint_base] at hm
    have hsm : s * m = m * s := mul_inv_eq_iff_eq_mul.mp hm
    change m * g * rationalPoints.map i a * (m * g)⁻¹ = s
    rw [mul_inv_rev, ← mul_assoc, mul_assoc m g, mul_assoc m, hg]
    exact (mul_inv_eq_iff_eq_mul.mpr hsm.symm)

section Pinning

variable [IsAffineHom G.X.hom] (P : SplitPinning G)

local instance inclClosed : IsClosedImmersion P.inclusion.hom.hom.left := P.isMaximalTorus.2.1

private theorem weyl_finite : Finite (weylImage P.inclusion) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  exact splitTorusWeylImageFinite K G P.torus P.isSplitTorus P.inclusion P.isMaximalTorus.2.1

private theorem normalizer_power (r : normalizerPoints P.inclusion) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : rationalPoints P.torus.toGrp,
      (r.val : rationalPoints G) ^ m = rationalPoints.map P.inclusion u := by
  have := weyl_finite P
  let v : weylImage P.inclusion := ⟨weylAction P.inclusion r, r, rfl⟩
  obtain ⟨m, hm, hv⟩ := (isOfFinOrder_of_finite v).exists_pow_eq_one
  have hw : weylAction P.inclusion (r ^ m) = weylAction P.inclusion 1 := by
    rw [map_pow, map_one]
    exact congrArg Subtype.val hv
  obtain ⟨u, hu⟩ := SplitPinning.exists_torus_mul_of_weylAction_eq (r ^ m) 1 hw
  rw [Subgroup.coe_one, mul_one, Subgroup.coe_pow] at hu
  exact ⟨m, hm, u, hu⟩

private theorem finite_conjugates [CharZero K] [IsAlgClosed K] (a : rationalPoints P.torus.toGrp) :
    {b : rationalPoints P.torus.toGrp | ∃ g : rationalPoints G,
      g * rationalPoints.map P.inclusion a * g⁻¹ = rationalPoints.map P.inclusion b}.Finite := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have : Mono P.inclusion.hom.hom := P.isMaximalTorus.2.1.mono_overHom
  have := weyl_finite P
  let S := {b : rationalPoints P.torus.toGrp | ∃ g : rationalPoints G,
      g * rationalPoints.map P.inclusion a * g⁻¹ = rationalPoints.map P.inclusion b}
  have aux (b : S) : ∃ n : normalizerPoints P.inclusion,
      n.val * rationalPoints.map P.inclusion a * n.val⁻¹ = rationalPoints.map P.inclusion b.val := by
    obtain ⟨g, hg⟩ := b.property
    obtain ⟨n, hn, he⟩ := normalizer_conjugator P.isMaximalTorus a b.val g hg
    exact ⟨⟨n, hn⟩, he⟩
  choose r hr using aux
  change Finite S
  refine Finite.of_injective (fun b => (⟨weylAction P.inclusion (r b), r b, rfl⟩ :
    weylImage P.inclusion)) ?_
  intro b c h
  obtain ⟨u, hu⟩ := SplitPinning.exists_torus_mul_of_weylAction_eq (r b) (r c)
    (congrArg Subtype.val h)
  have he := hr b
  rw [hu, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (r c).val,
    ← mul_assoc ((r c).val * _), hr c] at he
  change rationalPoints.map P.inclusion u * (rationalPoints.map P.inclusion c.val *
    (rationalPoints.map P.inclusion u)⁻¹) = rationalPoints.map P.inclusion b.val at he
  rw [← map_inv, ← map_mul, ← map_mul, ← mul_assoc, mul_comm u, mul_inv_cancel_right] at he
  exact Subtype.ext ((cancel_mono P.inclusion.hom.hom).mp he.symm)

end Pinning

-- Iterating an inner translate only introduces another inner factor.
private theorem translate (α : G ≅ G) (e : rationalPoints G) (n : ℕ) :
    ∃ q : rationalPoints G, ((fun a : G ≅ G => a ≪≫ adjointAt α e)^[n] (Iso.refl G)).hom =
      ((fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G)).hom ≫ (G.innerIso q).hom := by
  induction n with
  | zero => exact ⟨1, by rw [innerIso_one_hom, Category.comp_id]; rfl⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨e * (q ≫ α.hom.hom.hom), ?_⟩
    rw [Function.iterate_succ_apply', Iso.trans_hom, hq, adjointAt, Iso.trans_hom,
      Function.iterate_succ_apply', Iso.trans_hom, innerIso_mul_hom,
      Category.assoc, ← Category.assoc (G.innerIso q).hom, innerIso_hom_comp]
    simp only [Category.assoc]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)

private abbrev β := rationalPoints.map (adjointAt α N.e).hom

private theorem power_on_points (n : ℕ) (x : rationalPoints G) :
    (β N)^[n] x = x ≫ ((fun a : G ≅ G => a ≪≫ adjointAt α N.e)^[n]
        (Iso.refl G)).hom.hom.hom := by
  induction n with
  | zero => exact (Category.comp_id _).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Iso.trans_hom,
      Grp.comp_hom_hom, ← Category.assoc]
    rfl

private theorem power_restrict (n : ℕ) :
    N.P.inclusion ≫ ((fun a : G ≅ G => a ≪≫ adjointAt α N.e)^[n] (Iso.refl G)).hom =
      CommGroupScheme.groupHom ((Aut.of N.a.torusIso ^ n).asIso.hom) ≫ N.P.inclusion := by
  have hs := N.a.square
  rw [N.pinned] at hs
  induction n with
  | zero => rw [Function.iterate_zero_apply, Iso.refl_hom, Category.comp_id, pow_zero]
            exact (Category.id_comp _).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Iso.trans_hom, ← Category.assoc, ih,
      Category.assoc, hs, ← Category.assoc, pow_succ']
    rfl

private theorem torus_power (hα : ∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
      (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r) :
    ∃ k : ℕ, 0 < k ∧ ∃ u : rationalPoints N.P.torus.toGrp, ∀ x : rationalPoints G,
      (β N)^[k] x = N.sourceT u * x * (N.sourceT u)⁻¹ := by
  obtain ⟨n, hn, t, ht⟩ := hα
  obtain ⟨q, hq⟩ := translate α N.e n
  rw [ht, ← innerIso_mul_hom] at hq
  have hnorm := power_restrict N n
  rw [hq] at hnorm
  let r : normalizerPoints N.P.inclusion := ⟨q * t, (Aut.of N.a.torusIso ^ n).asIso, hnorm⟩
  have hi (x : rationalPoints G) : (β N)^[n] x = r.val * x * r.val⁻¹ := by
    rw [power_on_points, hq, comp_innerIso_hom, constantPoint_base]
  obtain ⟨m, hm, u, hu⟩ := normalizer_power N.P r
  refine ⟨n * m, Nat.mul_pos hn hm, u, fun x => ?_⟩
  change (β N)^[n * m] x = rationalPoints.map N.P.inclusion u * x *
    (rationalPoints.map N.P.inclusion u)⁻¹
  rw [← hu, Function.iterate_mul]
  clear hu hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', hi, ih, pow_succ']
    group

private abbrev torusMap := rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom)

private theorem restrict_β (t : rationalPoints N.P.torus.toGrp) :
    β N (N.sourceT t) = N.sourceT (torusMap N t) := by
  change (t ≫ N.P.inclusion.hom.hom) ≫ (adjointAt α N.e).hom.hom.hom =
    (t ≫ (CommGroupScheme.groupHom N.a.torusIso.hom).hom.hom) ≫ N.P.inclusion.hom.hom
  rw [← N.pinned, Category.assoc, ← Grp.comp_hom_hom, N.a.square,
    Grp.comp_hom_hom, Category.assoc]

private def product (t : rationalPoints N.P.torus.toGrp) : ℕ → rationalPoints N.P.torus.toGrp
  | 0 => 1
  | n + 1 => t * torusMap N (product t n)

private theorem ξ_product (t : rationalPoints N.P.torus.toGrp) (n : ℕ) :
    N.ξPoints (product N t n) = N.ξPoints t ^ n := by
  have fixed (s : rationalPoints N.P.torus.toGrp) : N.ξPoints (torusMap N s) = N.ξPoints s := by
    have h : N.ξPoints (s * (torusMap N s)⁻¹) = 1 := (N.kernel _).mpr ⟨s, rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact h.symm
  induction n with
  | zero => rw [product, map_one, pow_zero]
  | succ n ih => rw [product, map_mul, fixed, ih, pow_succ']

private theorem product_conj (t s : rationalPoints N.P.torus.toGrp) (g : rationalPoints G)
    (hg : (rationalTwist α).conj g (N.sourceT t * N.e) = N.sourceT s * N.e) (n : ℕ) :
    g⁻¹ * N.sourceT (product N t n) * (β N)^[n] g = N.sourceT (product N s n) := by
  have he : g⁻¹ * N.sourceT t * β N g = N.sourceT s := by
    refine mul_right_cancel (Eq.trans ?_ hg)
    change g⁻¹ * N.sourceT t * rationalPoints.map (adjointAt α N.e).hom g * N.e =
      g⁻¹ * (N.sourceT t * N.e) * (g ≫ α.hom.hom.hom)
    rw [rationalPoints.map_apply (adjointAt α N.e).hom, adjointAt, Iso.trans_hom, Grp.comp_hom_hom,
      ← Category.assoc, comp_innerIso_hom, constantPoint_base]
    group
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, product, map_mul, map_mul, ← restrict_β, ← restrict_β,
      Function.iterate_succ_apply', ← ih, ← he, map_mul, map_mul, map_inv]
    group

private theorem finite_parameters [CharZero K] [IsAlgClosed K]
    (hα : ∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
      (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r)
    (p : rationalPoints G) : (normParameters N p).Finite := by
  obtain ⟨k, hk, u, hu⟩ := torus_power N hα
  rcases (normParameters N p).eq_empty_or_nonempty with h | ⟨_, t, x, rfl, hx⟩
  · rw [h]
    exact Set.finite_empty
  let a := product N t k * u
  let S := {b : rationalPoints N.P.torus.toGrp | ∃ g : rationalPoints G,
    g * N.sourceT a * g⁻¹ = N.sourceT b}
  have hS : S.Finite := finite_conjugates N.P a
  have hb := hS.biUnion (fun b _ => finite_roots N.Q.isSplitTorus hk (N.ξPoints (b * u⁻¹)))
  refine hb.subset ?_
  rintro _ ⟨s, y, rfl, hy⟩
  let g := x * y⁻¹
  have hg : (rationalTwist α).conj g (N.sourceT t * N.e) = N.sourceT s * N.e := by
    rw [show g = x * y⁻¹ from rfl, Endoscopy.TwistedSpace.conj_mul, hx, ← hy,
      ← Endoscopy.TwistedSpace.conj_mul, mul_inv_cancel]
    change (1 : rationalPoints G)⁻¹ * _ * rationalPoints.mapEquiv α 1 = _
    rw [map_one, inv_one, one_mul, mul_one]
  apply Set.mem_iUnion₂.mpr
  refine ⟨product N s k * u, ⟨g⁻¹, ?_⟩, ?_⟩
  · have h := product_conj N t s g hg k
    rw [hu] at h
    dsimp only [a]
    rw [map_mul, map_mul, ← h]
    group
  · change N.ξPoints s ^ k = N.ξPoints (product N s k * u * u⁻¹)
    rw [mul_inv_cancel_right, ξ_product]

end NormParameters

/-- The endoscopic torus contributes finitely many values over each geometric class. -/
theorem normParametersFinite : NormParametersStatement.{u} := by
  intro K _ _ _ G H _ _ α θ N hα p
  exact NormParameters.finite_parameters N hα p

end Langlands.Stabilization.Descent
