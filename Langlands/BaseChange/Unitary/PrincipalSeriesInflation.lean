import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Aubert.General.Conjugation
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Principal series along a quotient with central kernel in the torus -/

noncomputable section

open MeasureTheory Topology
open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.ClosedSemidirect

universe u

variable {G A : Type u} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup A] [LocallyCompactSpace A]
  {B : BorelData G} {BA : BorelData A}

section Modulus

/-- The Haar modulus of the torus on the unipotent radical is transported along a homomorphism
that restricts to a topological isomorphism of the unipotent radicals. -/
theorem modulus_transport (p : G →* A) (pT : B.borel.M →* BA.borel.M)
    (hpT : ∀ m : B.borel.M, ((pT m : BA.borel.M) : A) = p m)
    (e : B.borel.U ≃ₜ* BA.borel.U) (he : ∀ u : B.borel.U, ((e u : BA.borel.U) : A) = p u)
    (m : B.borel.M) :
    BA.borel.modulus (pT m) = B.borel.modulus m := by
  let : LocallyCompactSpace B.borel.U := B.borel.closed_U.locallyCompactSpace
  let : LocallyCompactSpace BA.borel.U := BA.borel.closed_U.locallyCompactSpace
  let : MeasurableSpace B.borel.U := borel _
  let : BorelSpace B.borel.U := ⟨rfl⟩
  let : MeasurableSpace BA.borel.U := borel _
  let : BorelSpace BA.borel.U := ⟨rfl⟩
  apply Units.ext
  change mulEquivHaarChar (HaarModulus.normalizerConj BA.borel.U
      (Subgroup.inclusion BA.borel.normalizes (pT m))) =
    mulEquivHaarChar (HaarModulus.normalizerConj B.borel.U
      (Subgroup.inclusion B.borel.normalizes m))
  have hconj : HaarModulus.normalizerConj BA.borel.U
      (Subgroup.inclusion BA.borel.normalizes (pT m)) =
      (e.symm.trans (HaarModulus.normalizerConj B.borel.U
        (Subgroup.inclusion B.borel.normalizes m))).trans e.symm.symm := by
    ext v
    obtain ⟨u, rfl⟩ := e.surjective v
    change (pT m : A) * (e u : A) * (pT m : A)⁻¹ =
      ((e (HaarModulus.normalizerConj B.borel.U
        (Subgroup.inclusion B.borel.normalizes m) (e.symm (e u))) : BA.borel.U) : A)
    rw [ContinuousMulEquiv.symm_apply_apply, he, hpT, he]
    change p m * p u * (p m)⁻¹ = p ((m : G) * (u : G) * (m : G)⁻¹)
    simp only [map_mul, map_inv]
  rw [hconj, Aubert.General.mulEquivHaarChar_trans_symm]

/-- The half modulus is transported in the same way. -/
theorem halfModulus_transport (p : G →* A) (pT : B.borel.M →* BA.borel.M)
    (hpT : ∀ m : B.borel.M, ((pT m : BA.borel.M) : A) = p m)
    (e : B.borel.U ≃ₜ* BA.borel.U) (he : ∀ u : B.borel.U, ((e u : BA.borel.U) : A) = p u)
    (m : B.borel.M) :
    BA.borel.halfModulus (pT m) = B.borel.halfModulus m := by
  apply Units.ext
  rw [Triple.halfModulus_apply, Triple.halfModulus_apply,
    modulus_transport p pT hpT e he m]

end Modulus

section Radical

variable [SecondCountableTopology G] [T2Space A]

/-- A continuous homomorphism mapping `U` onto `U_A`, with kernel inside the torus, restricts to a
topological isomorphism of the unipotent radicals (open mapping theorem). -/
theorem exists_radicalEquiv (p : G →* A) (hp : Continuous p)
    (hU : ∀ u ∈ B.borel.U, p u ∈ BA.borel.U)
    (hUs : ∀ v ∈ BA.borel.U, ∃ u ∈ B.borel.U, p u = v)
    (hker : ∀ x, p x = 1 → x ∈ B.borel.M) :
    ∃ e : B.borel.U ≃ₜ* BA.borel.U, ∀ u : B.borel.U, ((e u : BA.borel.U) : A) = p u := by
  let pU : B.borel.U →* BA.borel.U :=
    (p.comp B.borel.U.subtype).codRestrict BA.borel.U fun u => hU u u.2
  have hinj : Function.Injective pU := by
    rw [injective_iff_map_eq_one]
    intro u hu
    have h1 : p u = 1 := congrArg Subtype.val hu
    have h2 : (u : G) ∈ B.borel.M ⊓ B.borel.U := ⟨hker _ h1, u.2⟩
    rw [B.borel.intersection, Subgroup.mem_bot] at h2
    exact Subtype.ext h2
  have hsurj : Function.Surjective pU := by
    rintro ⟨v, hv⟩
    obtain ⟨u, hu, rfl⟩ := hUs v hv
    exact ⟨⟨u, hu⟩, rfl⟩
  have hcont : Continuous pU := (hp.comp continuous_subtype_val).subtype_mk _
  have : LocallyCompactSpace B.borel.U := B.borel.closed_U.locallyCompactSpace
  have : LocallyCompactSpace BA.borel.U := BA.borel.closed_U.locallyCompactSpace
  have : SigmaCompactSpace B.borel.U := B.borel.closed_U.sigmaCompactSpace
  have hopen : IsOpenMap pU := pU.isOpenMap_of_sigmaCompact hsurj hcont
  let e0 := MulEquiv.ofBijective pU ⟨hinj, hsurj⟩
  let h := e0.toEquiv.toHomeomorphOfContinuousOpen hcont hopen
  exact ⟨{ e0 with
    continuous_toFun := h.continuous_toFun
    continuous_invFun := h.continuous_invFun }, fun u => rfl⟩

end Radical

namespace BorelData

variable (B)

/-- Principal series vectors are determined by their values. -/
theorem principalSeries_ext {χ : B.UnramifiedCharacter} {f g : B.principalSeries χ}
    (h : ∀ x, B.eval χ f x = B.eval χ g x) : f = g :=
  Subtype.ext (Subtype.ext (funext h))

/-- The covariance of a principal series vector, as a product of complex numbers. -/
theorem eval_mul_covariant (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (u : B.borel.U) (m : B.borel.M) (x : G) :
    B.eval χ f ((u : G) * m * x) =
      (B.borel.halfModulus m : ℂ) * (χ.toMonoidHom m : ℂ) * B.eval χ f x := by
  have h := B.trivialRadical.normalizedInductionFunctor_covariant
    χ.smoothCharacter.toSmoothRep f u m x
  refine h.trans ?_
  change (((1 : ℂˣ) : ℂ) * _) • ((χ.toMonoidHom m : ℂ) • B.eval χ f x) = _
  simp only [Units.val_one, one_mul, smul_eq_mul, mul_assoc]

/-- A principal series vector is fixed by one open subgroup under right translation. -/
theorem exists_openSubgroup_eval (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) :
    ∃ K : OpenSubgroup G, ∀ k ∈ K, ∀ x, B.eval χ f (x * k) = B.eval χ f x := by
  obtain ⟨K, hK⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  exact ⟨K, fun k hk x => hK ⟨k, hk⟩ x⟩

/-- The principal series vector with prescribed covariant, right-smooth values. -/
def principalSeriesFunction (χ : B.UnramifiedCharacter) (f : G → ℂ)
    (hcov : ∀ (u : B.borel.U) (m : B.borel.M) (x : G),
      f ((u : G) * m * x) = (B.borel.halfModulus m : ℂ) * (χ.toMonoidHom m : ℂ) * f x)
    (K : OpenSubgroup G) (hK : ∀ k ∈ K, ∀ x, f (x * k) = f x) : B.principalSeries χ :=
  B.trivialRadical.smoothFunctionOf B.borel.halfModulus
    χ.smoothCharacter.toSmoothRep.representation f
    (fun u m x => by
      rw [hcov]
      change _ = (((1 : ℂˣ) : ℂ) * _) • ((χ.toMonoidHom m : ℂ) • f x)
      simp only [Units.val_one, one_mul, smul_eq_mul, mul_assoc])
    K (fun k x => hK k k.2 x)

@[simp] theorem eval_principalSeriesFunction (χ : B.UnramifiedCharacter) (f : G → ℂ)
    (hcov : ∀ (u : B.borel.U) (m : B.borel.M) (x : G),
      f ((u : G) * m * x) = (B.borel.halfModulus m : ℂ) * (χ.toMonoidHom m : ℂ) * f x)
    (K : OpenSubgroup G) (hK : ∀ k ∈ K, ∀ x, f (x * k) = f x) (x : G) :
    B.eval χ (B.principalSeriesFunction χ f hcov K hK) x = f x := rfl

end BorelData

section Inflation

variable [SecondCountableTopology G] [T2Space A]

/-- **Inflation of principal series.** Let `p : G → A` be a continuous surjective homomorphism of
locally compact groups that maps the torus `M` into `M_A` through a surjection `pT`, maps `U` onto
`U_A`, and whose kernel lies in `M`. If `χ = ξ|_M · (ψ ∘ pT)` for a character `ξ` of `G` trivial on
`U` and on the level, then the twist of `I(χ)` by `ξ⁻¹` is isomorphic to the inflation of `I(ψ)`
along `p`; the isomorphism sends `F` to `x ↦ ξ(x) F(p(x))`. -/
theorem nonempty_equiv_twist_principalSeries (p : G →* A) (hp : Continuous p)
    (hps : Function.Surjective p)
    (pT : B.borel.M →* BA.borel.M) (hpTs : Function.Surjective pT)
    (hpT : ∀ m : B.borel.M, ((pT m : BA.borel.M) : A) = p m)
    (hU : ∀ u ∈ B.borel.U, p u ∈ BA.borel.U)
    (hUs : ∀ v ∈ BA.borel.U, ∃ u ∈ B.borel.U, p u = v)
    (hker : ∀ x, p x = 1 → x ∈ B.borel.M)
    (χ : B.UnramifiedCharacter) (ψ : BA.UnramifiedCharacter) (ξ : G →* ℂˣ)
    (hξU : B.borel.U ≤ ξ.ker) (hξK : B.level.subgroup ≤ ξ.ker)
    (hχ : χ.toMonoidHom = ξ.comp B.borel.M.subtype * ψ.toMonoidHom.comp pT) :
    Nonempty ((Langlands.twist ξ⁻¹ (B.principalSeries χ).representation).Equiv
      ((BA.principalSeries ψ).representation.comp p)) := by
  obtain ⟨e, he⟩ := exists_radicalEquiv p hp hU hUs hker
  have hδ := halfModulus_transport p pT hpT e he
  have hpo : IsOpenMap p := p.isOpenMap_of_sigmaCompact hps hp
  have hχm : ∀ m : B.borel.M,
      (χ.toMonoidHom m : ℂ) = (ξ m : ℂ) * (ψ.toMonoidHom (pT m) : ℂ) := by
    intro m
    rw [hχ]
    rfl
  have hξu : ∀ u ∈ B.borel.U, (ξ u : ℂ) = 1 := fun u hu => by
    rw [(MonoidHom.mem_ker).1 (hξU hu), Units.val_one]
  have hξk : ∀ k ∈ B.level.subgroup, (ξ k : ℂ) = 1 := fun k hk => by
    rw [(MonoidHom.mem_ker).1 (hξK hk), Units.val_one]
  -- the inflation map `F ↦ (x ↦ ξ(x) F(p x))`
  let Φf : BA.principalSeries ψ → B.principalSeries χ := fun F =>
    B.principalSeriesFunction χ (fun x => (ξ x : ℂ) * BA.eval ψ F (p x))
      (by
        intro u m x
        have hpu : p u = ((e u : BA.borel.U) : A) := (he u).symm
        rw [map_mul, map_mul, map_mul, map_mul, hpu, ← hpT m, BA.eval_mul_covariant, hδ m,
          Units.val_mul, Units.val_mul, hξu u u.2, hχm]
        ring)
      ((Classical.choose (BA.exists_openSubgroup_eval ψ F)).comap p hp ⊓ B.level.openSubgroup)
      (by
        intro k hk x
        have hk1 : p k ∈ Classical.choose (BA.exists_openSubgroup_eval ψ F) :=
          (OpenSubgroup.mem_inf.1 hk).1
        have hk2 : k ∈ B.level.subgroup := (OpenSubgroup.mem_inf.1 hk).2
        change (ξ (x * k) : ℂ) * BA.eval ψ F (p (x * k)) = (ξ x : ℂ) * BA.eval ψ F (p x)
        rw [map_mul, map_mul, Units.val_mul, hξk k hk2, mul_one,
          Classical.choose_spec (BA.exists_openSubgroup_eval ψ F) _ hk1])
  have hΦf : ∀ F x, B.eval χ (Φf F) x = (ξ x : ℂ) * BA.eval ψ F (p x) := fun _ _ => rfl
  let Φ : BA.principalSeries ψ →ₗ[ℂ] B.principalSeries χ :=
    { toFun := Φf
      map_add' := fun F1 F2 => B.principalSeries_ext fun x => by
        change (ξ x : ℂ) * (BA.eval ψ F1 (p x) + BA.eval ψ F2 (p x)) =
          (ξ x : ℂ) * BA.eval ψ F1 (p x) + (ξ x : ℂ) * BA.eval ψ F2 (p x)
        ring
      map_smul' := fun c F => B.principalSeries_ext fun x => by
        change (ξ x : ℂ) * (c • BA.eval ψ F (p x)) = c • ((ξ x : ℂ) * BA.eval ψ F (p x))
        simp only [smul_eq_mul]
        ring }
  have hΦ : ∀ F x, B.eval χ (Φ F) x = (ξ x : ℂ) * BA.eval ψ F (p x) := fun _ _ => rfl
  have hinj : Function.Injective Φ := by
    intro F1 F2 h
    apply BA.principalSeries_ext
    intro a
    obtain ⟨x, rfl⟩ := hps a
    have h' := congrArg (fun f => B.eval χ f x) h
    simp only [hΦ] at h'
    exact mul_left_cancel₀ (Units.ne_zero _) h'
  have hsurj : Function.Surjective Φ := by
    intro f
    let h : G → ℂ := fun x => (ξ x : ℂ)⁻¹ * B.eval χ f x
    have hfib : ∀ x y, p x = p y → h x = h y := by
      intro x y hxy
      have hc : p (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
      let c : B.borel.M := ⟨x * y⁻¹, hker _ hc⟩
      have hpc : pT c = 1 := Subtype.ext (by rw [hpT]; exact hc)
      have hx : x = ((1 : B.borel.U) : G) * (c : G) * y := by
        change x = 1 * (x * y⁻¹) * y
        group
      have hξx : (ξ x : ℂ) = (ξ c : ℂ) * (ξ y : ℂ) := by
        rw [← Units.val_mul, ← map_mul]
        exact congrArg (fun g => ((ξ g : ℂˣ) : ℂ)) (by change x = x * y⁻¹ * y; group)
      have hfx : B.eval χ f x = (ξ c : ℂ) * B.eval χ f y := by
        rw [hx, B.eval_mul_covariant, ← hδ c, hpc, map_one, hχm, hpc, map_one]
        simp
      simp only [h]
      rw [hfx, hξx]
      have h1 := Units.ne_zero (ξ c)
      have h2 := Units.ne_zero (ξ y)
      field_simp
    let s := Function.surjInv hps
    have hs : ∀ a, p (s a) = a := Function.surjInv_eq hps
    obtain ⟨Kf, hKf⟩ := B.exists_openSubgroup_eval χ f
    let K : OpenSubgroup G := Kf ⊓ B.level.openSubgroup
    have hhK : ∀ k ∈ K, ∀ x, h (x * k) = h x := by
      intro k hk x
      have hk1 : k ∈ Kf := (OpenSubgroup.mem_inf.1 hk).1
      have hk2 : k ∈ B.level.subgroup := (OpenSubgroup.mem_inf.1 hk).2
      simp only [h]
      rw [map_mul, Units.val_mul, hξk k hk2, mul_one, hKf k hk1]
    let KA : OpenSubgroup A :=
      { toSubgroup := K.toSubgroup.map p
        isOpen' := hpo _ K.isOpen }
    let F : BA.principalSeries ψ := BA.principalSeriesFunction ψ (fun a => h (s a))
      (by
        intro u' m' a
        obtain ⟨u, hu, hpu⟩ := hUs u' u'.2
        obtain ⟨m, rfl⟩ := hpTs m'
        rw [hfib (s ((u' : A) * (pT m : A) * a)) ((u : G) * (m : G) * s a)
          (by rw [hs, map_mul, map_mul, hs, hpT, hpu])]
        simp only [h]
        rw [show (u : G) = ((⟨u, hu⟩ : B.borel.U) : G) from rfl, B.eval_mul_covariant,
          map_mul, map_mul, Units.val_mul, Units.val_mul, hξu u hu, hχm, hδ m]
        have h1 := Units.ne_zero (ξ m)
        have h2 := Units.ne_zero (ξ (s a))
        field_simp)
      KA
      (by
        intro k' hk' a
        obtain ⟨k, hk, rfl⟩ := hk'
        rw [hfib (s (a * p k)) (s a * k) (by rw [hs, map_mul, hs]), hhK k hk])
    refine ⟨F, B.principalSeries_ext fun x => ?_⟩
    rw [hΦ, BA.eval_principalSeriesFunction, hfib (s (p x)) x (hs _)]
    simp only [h]
    rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  let E : Representation.Equiv ((BA.principalSeries ψ).representation.comp p)
      (Langlands.twist ξ⁻¹ (B.principalSeries χ).representation) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩) (fun g => by
      apply LinearMap.ext
      intro F
      apply B.principalSeries_ext
      intro x
      change (ξ x : ℂ) * BA.eval ψ F (p x * p g) =
        ((ξ⁻¹ g : ℂˣ) : ℂ) * ((ξ (x * g) : ℂ) * BA.eval ψ F (p (x * g)))
      rw [map_mul p, map_mul ξ, MonoidHom.inv_apply, Units.val_mul]
      have h1 := Units.ne_zero (ξ g)
      rw [Units.val_inv_eq_inv_val]
      field_simp)
  exact ⟨E.symm⟩

end Inflation

end Langlands.BaseChange.Unitary.PrincipalSeries
