import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesRingEquiv
import Langlands.LocalField.RingEquivTransport

/-! # Exceptional data and Whittaker functionals over isomorphic fields

Let `e : F ≃+* F'` be a ring isomorphism of nonarchimedean local fields and
`Φ : σ.Extension ≃* σ'.Extension` an isomorphism of covers of `GL_r` lying over `GL_r(e)` and
over an isomorphism `μ` of the coefficient groups. When the torus cocycles are the
Kazhdan–Patterson pairings of `H` and `H'` and `H' (e x) (e y) = μ (H x y)`, this module shows
that `Φ` carries the sections on diagonal `n`-th powers to each other, so that the exceptional
condition of Kazhdan–Patterson pulls back along corresponding inducing data. It then identifies
the Whittaker functionals on the images of corresponding intertwiners and concludes, in
`kpExceptionalWhittakerExistenceAtCover_ringEquiv`, that the conclusion of Kazhdan–Patterson,
Corollary II.2.6, at a fixed cover passes from `F` to `F'`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u v

section Pairing

variable {F : Type u} {F' : Type v} [Field F] [Field F'] (e : F ≃+* F') {r : ℕ}
  {A A' : Type*} [CommGroup A] [CommGroup A'] (μ : A ≃* A')
  {H : Fˣ →* Fˣ →* A} {H' : F'ˣ →* F'ˣ →* A'}
  (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y))

include hH in
/-- The torus pairings of compatible symbols are compatible. -/
theorem torusPairing_ringEquiv (c : ℤ) (t s : Fin r → Fˣ) :
    torusPairing H' c (fun i => Units.map e.toMonoidHom (t i))
        (fun i => Units.map e.toMonoidHom (s i)) = μ (torusPairing H c t s) := by
  have hprod (u : Fin r → Fˣ) :
      ∏ i, Units.map e.toMonoidHom (u i) = Units.map e.toMonoidHom (∏ i, u i) :=
    (map_prod _ _ _).symm
  rw [torusPairing_apply, torusPairing_apply, hprod, hprod, hH, map_mul, map_zpow]
  congr 1
  rw [map_prod]
  exact Finset.prod_congr rfl fun ij _ => hH _ _

variable {σ : CentralTwoCocycle (GeneralLinear r F) A}
  {σ' : CentralTwoCocycle (GeneralLinear r F') A'}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))
  (hΦinl : ∀ a, Φ (inl σ a) = inl σ' (μ a))
  {c : ℤ} (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hσ' : ∀ t u : Fin r → F'ˣ,
    σ' (diagonalUnits t, diagonalUnits u) = torusPairing H' c t u)

include hΦ in
/-- `Φ` of the section at a diagonal matrix, written in coordinates of the cover at `F'`. -/
theorem map_sectionMap_diagonalUnits (t : Fin r → Fˣ) :
    Φ (sectionMap σ (diagonalUnits t)) =
      inl σ' (Φ (sectionMap σ (diagonalUnits t))).left *
        sectionMap σ' (diagonalUnits (fun i => Units.map e.toMonoidHom (t i))) := by
  conv_lhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ'
    (Φ (sectionMap σ (diagonalUnits t)))]
  congr 2
  exact (hΦ _).trans (generalLinearRingEquiv_diagonalUnits e t)

include hH hΦ hΦinl hσ hσ' in
/-- `Φ` of the section at the `k`-th power of a diagonal matrix. -/
theorem map_sectionMap_diagonalUnits_pow (t : Fin r → Fˣ) (k : ℕ) :
    Φ (sectionMap σ (diagonalUnits (t ^ k))) =
      inl σ' ((Φ (sectionMap σ (diagonalUnits t))).left ^ k) *
        sectionMap σ' (diagonalUnits ((fun i => Units.map e.toMonoidHom (t i)) ^ k)) := by
  set b := (Φ (sectionMap σ (diagonalUnits t))).left
  set t' : Fin r → F'ˣ := fun i => Units.map e.toMonoidHom (t i)
  have hcomm (a : A') (x : σ'.Extension) : x * inl σ' a = inl σ' a * x :=
    Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center σ' a) x
  induction k with
  | zero =>
    simp only [pow_zero, map_one, one_mul]
    exact map_one Φ
  | succ k ih =>
    have ht' : t' ^ k = fun i => Units.map e.toMonoidHom ((t ^ k) i) := by
      funext i
      simp [t', Pi.pow_apply, map_pow]
    have hstep : sectionMap σ (diagonalUnits (t ^ (k + 1))) =
        (inl σ (σ (diagonalUnits (t ^ k), diagonalUnits t)))⁻¹ *
          (sectionMap σ (diagonalUnits (t ^ k)) * sectionMap σ (diagonalUnits t)) := by
      rw [NormalizedTwoCocycle.Extension.sectionMap_mul, inv_mul_cancel_left, ← map_mul,
        ← pow_succ]
    have hstep' : sectionMap σ' (diagonalUnits (t' ^ (k + 1))) =
        (inl σ' (σ' (diagonalUnits (t' ^ k), diagonalUnits t')))⁻¹ *
          (sectionMap σ' (diagonalUnits (t' ^ k)) * sectionMap σ' (diagonalUnits t')) := by
      rw [NormalizedTwoCocycle.Extension.sectionMap_mul, inv_mul_cancel_left, ← map_mul,
        ← pow_succ]
    have hτ : σ' (diagonalUnits (t' ^ k), diagonalUnits t') =
        μ (σ (diagonalUnits (t ^ k), diagonalUnits t)) := by
      rw [hσ', hσ, ht']
      exact torusPairing_ringEquiv e μ hH c (t ^ k) t
    rw [hstep, map_mul, map_mul, map_inv, hΦinl, ih,
      map_sectionMap_diagonalUnits e Φ hΦ t, hstep', hτ]
    set S₁ := sectionMap σ' (diagonalUnits (t' ^ k))
    set S₂ := sectionMap σ' (diagonalUnits t')
    set τ := μ (σ (diagonalUnits (t ^ k), diagonalUnits t))
    rw [mul_assoc (inl σ' (b ^ k)) S₁, ← mul_assoc S₁, hcomm b S₁, mul_assoc (inl σ' b),
      ← mul_assoc (inl σ' (b ^ k)), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_inv, ← map_mul,
      ← mul_assoc (inl σ' (b ^ (k + 1))), ← map_mul]
    rw [show τ⁻¹ * (b ^ k * b) = b ^ (k + 1) * τ⁻¹ by rw [pow_succ, mul_comm]]
    exact mul_assoc _ _ _

include hH hΦ hΦinl hσ hσ' in
/-- If the coefficients have exponent `n`, `Φ` carries the section at the `n`-th power of a
diagonal matrix to the section at the `n`-th power of its image. -/
theorem map_sectionMap_diagonalUnits_pow_of_exponent {n : ℕ} (hA' : ∀ a : A', a ^ n = 1)
    (t : Fin r → Fˣ) :
    Φ (sectionMap σ (diagonalUnits (t ^ n))) =
      sectionMap σ' (diagonalUnits ((fun i => Units.map e.toMonoidHom (t i)) ^ n)) := by
  rw [map_sectionMap_diagonalUnits_pow e μ hH Φ hΦ hΦinl hσ hσ' t n, hA', map_one, one_mul]

end Pairing

/-- The diagonal root cocharacters commute with a ring isomorphism. -/
theorem kpRootDiagonal_ringEquiv {F : Type u} {F' : Type v} [Field F] [Field F'] (e : F ≃+* F')
    {r : ℕ} (i j : Fin r) (x : Fˣ) :
    kpRootDiagonal i j (Units.map e.toMonoidHom x) =
      fun k => Units.map e.toMonoidHom (kpRootDiagonal i j x k) := by
  funext k
  simp only [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_apply]
  split_ifs <;> simp

section Exceptional

variable {F : Type u} {F' : Type v} [Field F] [Field F'] [ValuativeRel F] [ValuativeRel F']
  [TopologicalSpace F] [TopologicalSpace F'] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField F'] (e : F ≃+* F') (he : Continuous e) (he' : Continuous e.symm)
  {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {σ' : CentralTwoCocycle (GeneralLinear r F') (rootsOfUnity n F')}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))
  (μ : rootsOfUnity n F ≃* rootsOfUnity n F') (hΦinl : ∀ a, Φ (inl σ a) = inl σ' (μ a))
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {H' : F'ˣ →* F'ˣ →* rootsOfUnity n F'}
  (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y))
  {c : ℤ} (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hA' : ∀ a : rootsOfUnity n F', a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hσ' : ∀ t u : Fin r → F'ˣ,
    σ' (diagonalUnits t, diagonalUnits u) = torusPairing H' c t u)
  {D : LocalSplitData (projection σ)} {D' : LocalSplitData (projection σ')}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ε' : FaithfulCoefficientCharacter (rootsOfUnity n F')}

include hH hΦinl in
/-- The root power characters of corresponding inducing data agree along `e`. -/
theorem KPPrincipalSeriesCharacter.Corresponds.kpRootPowerCharacter_eq
    {P : KPPrincipalSeriesCharacter σ D ε} {P' : KPPrincipalSeriesCharacter σ' D' ε'}
    (h : P.Corresponds e Φ hΦ P') (i j : Fin r) (x : Fˣ) :
    kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j x =
      kpRootPowerCharacter σ' H' c n hA' hσ' P'.centralCharacter i j
        (Units.map e.toMonoidHom x) := by
  change P.character _ = P'.character _
  rw [← h.character_eq]
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  change Φ (sectionMap σ (diagonalUnits (kpRootDiagonal i j x ^ n))) =
    sectionMap σ' (diagonalUnits (kpRootDiagonal i j (Units.map e.toMonoidHom x) ^ n))
  rw [kpRootDiagonal_ringEquiv e i j x]
  exact map_sectionMap_diagonalUnits_pow_of_exponent e μ hH Φ hΦ hΦinl hσ hσ' hA' _

include he he' hH hΦinl in
/-- The exceptional condition pulls back along corresponding inducing data. -/
theorem KPPrincipalSeriesCharacter.Corresponds.isKPExceptionalCharacter
    {P : KPPrincipalSeriesCharacter σ D ε} {P' : KPPrincipalSeriesCharacter σ' D' ε'}
    (h : P.Corresponds e Φ hΦ P')
    (hP' : IsKPExceptionalCharacter σ' H' c hA' hσ' P'.centralCharacter) :
    IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter := by
  intro i j hij
  refine MonoidHom.ext fun x => ?_
  rw [h.kpRootPowerCharacter_eq e Φ hΦ μ hΦinl hH hA hA' hσ hσ' i j x,
    DFunLike.congr_fun (hP' i j hij) (Units.map e.toMonoidHom x)]
  apply Units.ext
  rw [kpAbsoluteValueCharacter_apply, kpAbsoluteValueCharacter_apply, Units.coe_map]
  exact congrArg _ (LocalField.residueNormalizedAbsoluteValue_map e he he' (x : F))

end Exceptional

section WhittakerFunctionals

variable {R : Type*} [CommRing R] {G G' : Type*} [Group G] [Group G'] (Φ : G ≃* G')
  {N : Subgroup G} {N' : Subgroup G'} (hN : ∀ x, Φ x ∈ N' ↔ x ∈ N)
  {θ : N →* Rˣ} {θ' : N' →* Rˣ} (hθ : ∀ x : N, θ' ⟨Φ x, (hN x).mpr x.property⟩ = θ x)
  {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {ρ : Representation R G V} {ρ' : Representation R G' V'} (L : V ≃ₗ[R] V')
  (hL : ∀ x v, L (ρ x v) = ρ' (Φ x) (L v))

/-- Whittaker functionals correspond under a group isomorphism `Φ` that matches the subgroups and
the characters, and a linear isomorphism `L` that intertwines the representations through `Φ`:
the functional `ℓ'` goes to `ℓ' ∘ L`. -/
def whittakerFunctionalsEquiv :
    Whittaker.functionals N' θ' ρ' ≃ₗ[R] Whittaker.functionals N θ ρ where
  toFun ℓ := ⟨ℓ.val ∘ₗ L.toLinearMap, fun x v => by
    change ℓ.val (L (ρ x v)) = (θ x : R) * ℓ.val (L v)
    rw [hL, ← hθ x]
    exact ℓ.property ⟨Φ x, (hN x).mpr x.property⟩ (L v)⟩
  invFun ℓ := ⟨ℓ.val ∘ₗ L.symm.toLinearMap, fun x v => by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := Φ.surjective x
    have hy : y ∈ N := (hN y).mp hx
    have hv : L.symm (ρ' (Φ y) v) = ρ y (L.symm v) := by
      apply L.injective
      rw [hL, L.apply_symm_apply, L.apply_symm_apply]
    change ℓ.val (L.symm (ρ' (Φ y) v)) = (θ' ⟨Φ y, hx⟩ : R) * ℓ.val (L.symm v)
    rw [hv, ℓ.property ⟨y, hy⟩ (L.symm v), ← hθ ⟨y, hy⟩]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  left_inv ℓ := Subtype.ext (LinearMap.ext fun v => congrArg ℓ.val (L.apply_symm_apply v))
  right_inv ℓ := Subtype.ext (LinearMap.ext fun v => congrArg ℓ.val (L.symm_apply_apply v))

end WhittakerFunctionals

/-- The pullback of a unitary additive character along a homeomorphic ring isomorphism. -/
def _root_.Langlands.HarmonicAnalysis.UnitaryAdditiveCharacter.comapRingEquiv
    {F : Type u} {F' : Type v} [Field F] [Field F'] [TopologicalSpace F] [TopologicalSpace F']
    (ψ' : HarmonicAnalysis.UnitaryAdditiveCharacter F') (e : F ≃+* F') (he : Continuous e) :
    HarmonicAnalysis.UnitaryAdditiveCharacter F where
  toAddChar := ψ'.toAddChar.compAddMonoidHom e.toAddMonoidHom
  continuous_toFun := ψ'.continuous_toFun.comp he
  nontrivial h := ψ'.nontrivial (DFunLike.ext _ _ fun y => by
    simpa [AddChar.compAddMonoidHom_apply] using DFunLike.congr_fun h (e.symm y))

section Whittaker

variable {F : Type u} {F' : Type v} [Field F] [Field F'] [ValuativeRel F] [ValuativeRel F']
  [TopologicalSpace F] [TopologicalSpace F'] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField F'] (e : F ≃+* F') (he : Continuous e) {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {σ' : CentralTwoCocycle (GeneralLinear (r + 1) F') (rootsOfUnity n F')}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))
  (hn : (n : F) ≠ 0) (hn' : (n : F') ≠ 0)

/-- The standard generic character at `F'` restricted along `Φ` is the standard generic character
at `F` for the pulled-back additive character. -/
theorem kpWhittakerCharacter_ringEquiv (D : LocalSplitData (projection σ))
    (D' : LocalSplitData (projection σ')) (ψ' : HarmonicAnalysis.UnitaryAdditiveCharacter F')
    (x : kpWhittakerSubgroup σ D hn) :
    kpWhittakerCharacter σ' D' hn' ψ'
        ⟨Φ x, (map_mem_kpParabolicTriple_U_iff e Φ hΦ D D' hn hn' x).mpr x.property⟩ =
      kpWhittakerCharacter σ D hn (ψ'.comapRingEquiv e he) x := by
  apply Units.ext
  rw [kpWhittakerCharacter_apply, kpWhittakerCharacter_apply]
  change ψ'.complex (∑ i : Fin r, (projection σ' (Φ x.val)).val i.castSucc i.succ) =
    ψ'.complex (e (∑ i : Fin r, (projection σ x.val).val i.castSucc i.succ))
  rw [hΦ, map_sum e]
  rfl

variable {D : LocalSplitData (projection σ)} {D' : LocalSplitData (projection σ')}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ε' : FaithfulCoefficientCharacter (rootsOfUnity n F')}
  {P : KPPrincipalSeriesCharacter σ D ε} {P' : KPPrincipalSeriesCharacter σ' D' ε'}
  (hcont : @Continuous _ _ D.topology D'.topology Φ)
  (hcont' : @Continuous _ _ D'.topology D.topology Φ.symm)

/-- The images of corresponding intertwiners are identified by the inverse principal series
isomorphism of the target. -/
def KPPrincipalSeriesCharacter.Corresponds.intertwinerRangeEquiv (h : P.Corresponds e Φ hΦ P')
    {w : Equiv.Perm (Fin (r + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (r + 1) F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation (r + 1) F' w) (hgg' : Φ g = g')
    (I' : KPPrincipalSeriesIntertwiner hn' P' (P'.weylTwist hg')) :
    LinearMap.range (h.intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I').toLinearMap
      ≃ₗ[ℂ] LinearMap.range I'.toLinearMap :=
  letI := D.topology
  letI := D'.topology
  let TP := h.principalSeriesTransport e Φ hΦ hcont hn hn' hcont'
  let TQ := (h.weylTwist e Φ hΦ hg hg' hgg').principalSeriesTransport e Φ hΦ hcont hn hn' hcont'
  LinearEquiv.ofSubmodules TQ.symm.toLinearEquiv _ _ (by
    ext w'
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨TP.symm v, (TQ.symm_apply_apply _).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨_, ⟨TP v, rfl⟩, ?_⟩
      change TQ.symm (TQ (I' (TP.symm (TP v)))) = I' v
      rw [TQ.symm_apply_apply, TP.symm_apply_apply])

include he in
/-- The Whittaker functionals on the images of corresponding intertwiners have the same rank, for
the additive character at `F'` and its pullback to `F`. -/
theorem KPPrincipalSeriesCharacter.Corresponds.lift_rank_kpWhittakerFunctionals
    (h : P.Corresponds e Φ hΦ P') {w : Equiv.Perm (Fin (r + 1))} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (r + 1) F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation (r + 1) F' w) (hgg' : Φ g = g')
    (I' : KPPrincipalSeriesIntertwiner hn' P' (P'.weylTwist hg'))
    (ψ' : HarmonicAnalysis.UnitaryAdditiveCharacter F') :
    letI := D.topology
    letI := D'.topology
    Cardinal.lift.{v} (Module.rank ℂ (kpWhittakerFunctionals σ D hn (ψ'.comapRingEquiv e he)
      (kpPrincipalSeriesIntertwinerImage hn
        (h.intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I')).obj.representation)) =
    Cardinal.lift.{u} (Module.rank ℂ (kpWhittakerFunctionals σ' D' hn' ψ'
      (kpPrincipalSeriesIntertwinerImage hn' I').obj.representation)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace σ'.Extension := D'.topology
  let TQ := (h.weylTwist e Φ hΦ hg hg' hgg').principalSeriesTransport e Φ hΦ hcont hn hn' hcont'
  have E := whittakerFunctionalsEquiv
    (ρ := (kpPrincipalSeriesIntertwinerImage hn
      (h.intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I')).obj.representation)
    (ρ' := (kpPrincipalSeriesIntertwinerImage hn' I').obj.representation) Φ
    (fun x => map_mem_kpParabolicTriple_U_iff e Φ hΦ D D' hn hn' x)
    (kpWhittakerCharacter_ringEquiv e he Φ hΦ hn hn' D D' ψ')
    (h.intertwinerRangeEquiv e Φ hΦ hn hn' hcont hcont' hg hg' hgg' I')
    (fun x v => Subtype.ext
      (Representation.IntertwiningMap.isIntertwining _ _ TQ.symm.toIntertwiningMap x v.val))
  exact (LinearEquiv.lift_rank_eq E).symm

end Whittaker

section AtCover

variable {F : Type u} {F' : Type v} [Field F] [Field F'] [ValuativeRel F] [ValuativeRel F']
  [TopologicalSpace F] [TopologicalSpace F'] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField F'] (e : F ≃+* F') (he : Continuous e) (he' : Continuous e.symm)
  {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {σ' : CentralTwoCocycle (GeneralLinear (r + 1) F') (rootsOfUnity n F')}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))
  (μ : rootsOfUnity n F ≃* rootsOfUnity n F') (hΦinl : ∀ a, Φ (inl σ a) = inl σ' (μ a))
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {H' : F'ˣ →* F'ˣ →* rootsOfUnity n F'}
  (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y))
  {c : ℤ} {hn : (n : F) ≠ 0} {hn' : (n : F') ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {hA' : ∀ a : rootsOfUnity n F', a ^ n = 1}
  {hσ : ∀ t u : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u}
  {hσ' : ∀ t u : Fin (r + 1) → F'ˣ,
    σ' (diagonalUnits t, diagonalUnits u) = torusPairing H' c t u}

include he he' hΦ hΦinl hH in
/-- The conclusion of Kazhdan–Patterson, Corollary II.2.6, at a fixed cover passes along an
isomorphism of covers lying over `GL_{r+1}(e)` and over an isomorphism `μ` of the roots of unity,
when the symbols satisfy `H' (e x) (e y) = μ (H x y)`. -/
theorem kpExceptionalWhittakerExistenceAtCover_ringEquiv
    (hF : KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ) :
    KPExceptionalWhittakerExistenceAtCover σ' H' c hn' hA' hσ' := by
  intro D' ε' P' hP' g' hg' _ μ' hμ' I' hI' ψ'
  let θ := generalLinearContinuousEquiv (r := r + 1) e he he'
  let D : LocalSplitData (projection σ) := LocalSplitData.comap (π := projection σ) Φ θ hΦ D'
  have hcont : @Continuous _ _ D.topology D'.topology Φ :=
    LocalSplitData.continuous_comap Φ θ hΦ D'
  have hcont' : @Continuous _ _ D'.topology D.topology Φ.symm :=
    LocalSplitData.continuous_comap_symm Φ θ hΦ D'
  let ε : FaithfulCoefficientCharacter (rootsOfUnity n F) :=
    ⟨ε'.val.comp μ.toMonoidHom, ε'.property.comp μ.injective⟩
  have hε : ∀ a, ε'.val (μ a) = ε.val a := fun _ => rfl
  let P := KPPrincipalSeriesCharacter.comap e Φ hΦ μ hΦinl hcont hε P'
  have h : P.Corresponds e Φ hΦ P' :=
    KPPrincipalSeriesCharacter.corresponds_comap e Φ hΦ μ hΦinl hcont hε P'
  have hP := h.isKPExceptionalCharacter e he he' Φ hΦ μ hΦinl hH hA hA' hσ hσ' hP'
  have hgg' : Φ (Φ.symm g') = g' := Φ.apply_symm_apply g'
  have hg : projection σ (Φ.symm g') = GeneralLinear.permutation (r + 1) F Fin.revPerm := by
    apply (generalLinearRingEquiv (r := r + 1) e).injective
    rw [← hΦ, hgg', hg', generalLinearRingEquiv_permutation]
  obtain ⟨h1, h2⟩ := hF D ε P hP (Φ.symm g') hg
    (KPPrincipalSeriesCharacter.intertwiningMeasureComap e Φ hΦ hcont hn hn' hcont' hgg' μ')
    (KPPrincipalSeriesCharacter.isHaarMeasure_intertwiningMeasureComap e Φ hΦ hcont hn hn' hcont' hgg' μ' hμ')
    (h.intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I')
    (h.hasKPIntertwiningIntegral_intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' μ'
      I' hI')
    (ψ'.comapRingEquiv e he)
  have hr := h.lift_rank_kpWhittakerFunctionals e he Φ hΦ hn hn' hcont hcont' hg hg' hgg' I' ψ'
  refine ⟨fun hpos => ?_, fun hone => ?_⟩
  · refine pos_iff_ne_zero.mpr fun hz => (pos_iff_ne_zero.mp (h1 hpos)) ?_
    exact Cardinal.lift_eq_zero.mp (hr.trans ((congrArg Cardinal.lift hz).trans Cardinal.lift_zero))
  · have h0 := congrArg Cardinal.lift.{v} (h2 hone)
    rw [hr, Cardinal.lift_one] at h0
    exact Cardinal.lift_eq_one.mp h0

end AtCover

end Langlands.KazhdanPatterson
