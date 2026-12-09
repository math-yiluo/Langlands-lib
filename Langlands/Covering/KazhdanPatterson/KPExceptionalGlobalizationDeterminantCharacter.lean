import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition
import Langlands.Covering.KazhdanPatterson.TorusRadical
import Langlands.Covering.KazhdanPatterson.TorusRestriction
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Topology.ComplexCharacterExtension

/-! # Central characters of the covered torus without root characters factor through `det` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter
open scoped _root_.Topology
open GeneralLinear.BlockShape (singletons singletonLevi singletonLeviUnits)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

section Algebra

/-- A tuple in the scalar-times-powers subgroup with product `1` is the `n`-th power of a tuple
with product `1`, when `r ≥ 1`. -/
theorem exists_pow_eq_of_mem_torusScalarPowerSubgroup {U : Type*} [CommGroup U] {c : ℤ}
    {n r : ℕ} (hr : 0 < r) {t : Fin r → U} (ht : t ∈ torusScalarPowerSubgroup c n r)
    (hdet : ∏ k, t k = 1) : ∃ u : Fin r → U, u ^ n = t ∧ ∏ k, u k = 1 := by
  classical
  obtain ⟨δ, ⟨b, hb⟩, h⟩ := ht
  change b ^ n = δ ^ ((r : ℤ) - 1 + 2 * r * c) at hb
  have h' (i : Fin r) : ∃ a : U, a ^ n = t i / δ := h i
  choose w hw using h'
  have ht' (i : Fin r) : t i = δ * w i ^ n := by
    rw [hw i, mul_div_cancel]
  set W := ∏ k, w k
  have hW : W ^ n = (δ ^ r)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hdet, Finset.prod_congr rfl fun i _ => ht' i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  set d : U := W ^ (-(1 + 2 * c)) * b⁻¹
  have hd : d ^ n = δ := by
    have hWz : W ^ (n : ℤ) = δ ^ (-(r : ℤ)) := by
      rw [zpow_natCast, hW, zpow_neg, zpow_natCast]
    have hbz : b ^ (n : ℤ) = δ ^ ((r : ℤ) - 1 + 2 * r * c) := by
      rw [zpow_natCast, hb]
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, mul_comm (-(1 + 2 * c)) (n : ℤ), zpow_mul, hWz,
      inv_zpow, hbz, ← zpow_mul, ← zpow_neg, ← zpow_add]
    conv_rhs => rw [← zpow_one δ]
    congr 1
    ring
  let u₀ : Fin r → U := fun i => d * w i
  have hu₀ : u₀ ^ n = t := by
    funext i
    change (d * w i) ^ n = t i
    rw [mul_pow, hd, ht' i]
  set ζ := ∏ k, u₀ k
  have hζ : ζ ^ n = 1 := by
    rw [← Finset.prod_pow, ← hdet]
    exact Finset.prod_congr rfl fun i _ => congrFun hu₀ i
  let i₀ : Fin r := ⟨0, hr⟩
  refine ⟨u₀ * Pi.mulSingle i₀ ζ⁻¹, ?_, ?_⟩
  · rw [mul_pow, hu₀, ← Pi.mulSingle_pow, inv_pow, hζ, inv_one, Pi.mulSingle_one, mul_one]
  · simp only [Pi.mul_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_pi_mulSingle']
    simp only [Finset.mem_univ, ↓reduceIte]
    exact mul_inv_cancel ζ

end Algebra

section Topology

/-- A homomorphism of topological groups is open if composing it with a continuous homomorphism
gives a power map that sends the identity neighborhood filter to itself. -/
theorem isOpenMap_of_comp_eq_pow {A B : Type*} [Group A] [CommGroup B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B] (f : A →* B) (g : B →* A)
    (hg : Continuous g) {e : ℕ} (hfg : ∀ y, f (g y) = y ^ e) (hpow : PowerMapOpenAtOne B e) :
    IsOpenMap f := by
  rw [isOpenMap_iff_nhds_le]
  intro a
  have hlim : Tendsto (fun y : B => a * g y) (𝓝 1) (𝓝 a) := by
    have h : Tendsto (fun y : B => a * g y) (𝓝 1) (𝓝 (a * g 1)) :=
      ((continuous_const : Continuous fun _ : B => a).mul hg).tendsto 1
    rwa [map_one, mul_one] at h
  calc 𝓝 (f a) = map (fun y : B => f a * y) (𝓝 1) := (map_mul_left_nhds_one (f a)).symm
    _ = map (fun y : B => f a * y) (map (fun y : B => y ^ e) (𝓝 1)) := by
      unfold PowerMapOpenAtOne at hpow
      rw [hpow]
    _ = map f (map (fun y : B => a * g y) (𝓝 1)) := by
      rw [map_map, map_map]
      congr 1
      funext y
      simp only [Function.comp_apply, map_mul, hfg]
    _ ≤ map f (𝓝 a) := map_mono hlim

/-- Descend and extend a continuous complex character along an open homomorphism from a
topological group to an abelian topological group, when the character is trivial on the kernel. -/
theorem exists_continuous_complex_character_of_isOpenMap {A B : Type*} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] (f : A →ₜ* B) (hf : IsOpenMap f) (η : A →ₜ* ℂˣ)
    (hker : f.toMonoidHom.ker ≤ η.toMonoidHom.ker) :
    ∃ χ : B →ₜ* ℂˣ, ∀ a, χ (f a) = η a := by
  let g := f.toMonoidHom.rangeRestrict
  have hgker : g.ker ≤ η.toMonoidHom.ker := fun a ha => hker (congrArg Subtype.val ha)
  let ψ : f.toMonoidHom.range →* ℂˣ :=
    g.liftOfSurjective f.toMonoidHom.rangeRestrict_surjective ⟨η.toMonoidHom, hgker⟩
  have hψ (a : A) : ψ (g a) = η a :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hq : Topology.IsQuotientMap g :=
    (hf.codRestrict _).isQuotientMap
      (f.continuous.subtype_mk _) f.toMonoidHom.rangeRestrict_surjective
  have hcψ : Continuous ψ := hq.continuous_iff.mpr (by
    convert η.continuous using 1
    exact funext hψ)
  have hopen : IsOpen (f.toMonoidHom.range : Set B) := by
    change IsOpen (Set.range f)
    simpa only [Set.image_univ] using hf Set.univ isOpen_univ
  obtain ⟨χ, hχ⟩ :=
    Langlands.Topology.exists_continuous_complex_character_extension _ hopen ⟨ψ, hcψ⟩
  exact ⟨χ, fun a => (hχ (g a)).trans (hψ a)⟩

/-- Powers with exponent nonzero in a nonarchimedean local field send the identity neighborhood
filter of its unit group to itself. -/
theorem localFieldPowerMapOpenAtOne_units {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (e : ℕ) (he : (e : F) ≠ 0) :
    PowerMapOpenAtOne Fˣ e := by
  let : NontriviallyNormedField F := Langlands.GaloisCohomology.Local.nontriviallyNormedField F
  have : CompleteSpace F := Langlands.GaloisCohomology.Local.completeSpace_nontriviallyNormedField F
  exact powerMapOpenAtOne_units (F := F) (R := F) e he

end Topology

section Torus

variable {r : ℕ} {L A : Type*} [Field L] [CommGroup A]

/-- The preimage of the singleton Levi subgroup is the preimage of the diagonal torus. -/
theorem leviPreimage_singletons_eq_diagonalPreimage (σ : CentralTwoCocycle (GeneralLinear r L) A) :
    leviPreimage (singletons r) σ = diagonalPreimage σ := by
  ext x
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨singletonLeviUnits L m, ?_⟩
    rw [← leviEmbedding_singletonLevi_eq_diagonalUnits,
      GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits]
    exact hm
  · rintro ⟨t, ht⟩
    exact ⟨singletonLevi L t, (leviEmbedding_singletonLevi_eq_diagonalUnits t).trans ht⟩

variable (σ : CentralTwoCocycle (GeneralLinear r L) A) (H : Lˣ →* Lˣ →* A) (c : ℤ) (n : ℕ)
  (hσ : ∀ t u : Fin r → Lˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hσ in
/-- An element of the centre of the covered torus lies over a diagonal matrix whose entries form a
tuple in the scalar-times-powers subgroup, when the radical of the pairing is the `n`-th powers. -/
theorem exists_right_eq_of_mem_center (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hA : ∀ a : A, a ^ n = 1) (hrad : ∀ a : Lˣ, (∀ b, H a b = 1) ↔ ∃ u : Lˣ, u ^ n = a)
    (x : Subgroup.center (leviPreimage (singletons r) σ)) :
    ∃ t ∈ torusScalarPowerSubgroup c n r,
      ((x : leviPreimage (singletons r) σ) : σ.Extension).right = diagonalUnits t := by
  let T := leviPreimage (singletons r) σ
  let hT := (leviPreimage_singletons_eq_diagonalPreimage σ).symm
  let eT : TorusCover (r := r) H c ≃* T :=
    (torusCoverEquiv σ H c hσ).trans (MulEquiv.subgroupCongr hT)
  let y := eT.symm x.val
  have hy : y ∈ Subgroup.center (TorusCover (r := r) H c) := by
    rw [← Subgroup.map_center_eq eT.symm]
    exact ⟨x.val, x.property, rfl⟩
  rw [torusCover_center_eq, torusRadical_eq_scalarPowerSubgroup H c n hskew hA hrad] at hy
  refine ⟨y.right, hy, ?_⟩
  rw [← eT.apply_symm_apply x.val]
  change (↑(MulEquiv.subgroupCongr hT (torusCoverEquiv σ H c hσ y)) : σ.Extension).right = _
  rw [MulEquiv.subgroupCongr_apply, torusCoverEquiv_right]

/-- The determinant of the matrix under an element of the covered torus. -/
def kpTorusCenterDeterminant : Subgroup.center (leviPreimage (singletons r) σ) →* Lˣ :=
  Matrix.GeneralLinearGroup.det.comp ((projection σ).comp
    ((leviPreimage (singletons r) σ).subtype.comp
      (Subgroup.center (leviPreimage (singletons r) σ)).subtype))

theorem kpTorusCenterDeterminant_apply (x : Subgroup.center (leviPreimage (singletons r) σ)) :
    kpTorusCenterDeterminant σ x =
      Matrix.GeneralLinearGroup.det ((x : leviPreimage (singletons r) σ) : σ.Extension).right :=
  rfl

omit [CommGroup A] in
theorem det_diagonalUnits_eq_prod (t : Fin r → Lˣ) :
    Matrix.GeneralLinearGroup.det (diagonalUnits t) = ∏ k, t k :=
  Langlands.GeneralLinear.Iwasawa.det_diagonalUnits t

variable (hA : ∀ a : A, a ^ n = 1)

include hσ in
/-- If a character of the centre of the covered torus has trivial root characters at the simple
roots, its value at the torus power section of a tuple depends only on the product of the tuple:
it is the value at the tuple with this product in the first position. -/
theorem kpTorusPowerSection_eq_of_kpRootPowerCharacter
    (ξ : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (hξ : ∀ i j : Fin r, i.val + 1 = j.val → kpRootPowerCharacter σ H c n hA hσ ξ i j = 1)
    (hr : 0 < r) (u : Fin r → Lˣ) :
    ξ (kpTorusPowerSection σ H c n hA hσ u) =
      ξ (kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle ⟨0, hr⟩ (∏ k, u k))) := by
  classical
  let θ := ξ.comp (kpTorusPowerSection σ H c n hA hσ)
  have hstep (k : ℕ) (hk : k + 1 < r) (x : Lˣ) :
      θ (Pi.mulSingle ⟨k, Nat.lt_of_succ_lt hk⟩ x) = θ (Pi.mulSingle ⟨k + 1, hk⟩ x) := by
    have h := DFunLike.congr_fun (hξ ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ rfl) x
    change θ (kpRootDiagonal _ _ x) = 1 at h
    rw [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv,
      mul_inv_eq_one] at h
    exact h
  have hall (k : ℕ) (hk : k < r) (x : Lˣ) :
      θ (Pi.mulSingle ⟨k, hk⟩ x) = θ (Pi.mulSingle ⟨0, hr⟩ x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← hstep k hk x, ih]
  let φ := θ.comp (MonoidHom.mulSingle (fun _ : Fin r => Lˣ) ⟨0, hr⟩)
  calc θ u = θ (∏ k, Pi.mulSingle k (u k)) := by rw [Finset.univ_prod_mulSingle]
    _ = ∏ k, θ (Pi.mulSingle k (u k)) := map_prod θ _ _
    _ = ∏ k, φ (u k) := Finset.prod_congr rfl fun k _ => hall k.val k.isLt (u k)
    _ = φ (∏ k, u k) := (map_prod φ _ _).symm

end Torus

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hσ in
/-- **Characters of the centre of the covered torus without root characters.** Let `ξ` be a
continuous character of the centre of the covered torus, trivial on the elements over the identity
and with trivial root characters `ξ_α^n` at the simple roots. Then `ξ` is `ψ ∘ det` for a
continuous character `ψ` of `F^×`. -/
theorem exists_continuous_character_comp_kpTorusCenterDeterminant
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ξ : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ)
    (hξc : letI := D.topology; Continuous ξ)
    (hgen : ∀ z : Subgroup.center (leviPreimage (singletons r) σ),
      ((z : leviPreimage (singletons r) σ) : σ.Extension).right = 1 → ξ z = 1)
    (hroot : ∀ i j : Fin r, i.val + 1 = j.val → kpRootPowerCharacter σ H c n hA hσ ξ i j = 1) :
    ∃ ψ : Fˣ →ₜ* ℂˣ, ∀ z, ψ (kpTorusCenterDeterminant σ z) = ξ z := by
  classical
  let Z := Subgroup.center (leviPreimage (singletons r) σ)
  -- `ξ` only depends on the projection
  have hright (z z' : Z) (h : ((z : leviPreimage (singletons r) σ) : σ.Extension).right =
      ((z' : leviPreimage (singletons r) σ) : σ.Extension).right) : ξ z = ξ z' := by
    have h1 : ((z⁻¹ * z' : Z) : σ.Extension).right = 1 := by
      change projection σ ((z : σ.Extension)⁻¹ * z') = 1
      rw [map_mul, map_inv]
      change (z : σ.Extension).right⁻¹ * (z' : σ.Extension).right = 1
      rw [h, inv_mul_cancel]
    have h2 := hgen _ h1
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact ⟨1, fun z => (hgen z (Subsingleton.elim _ _)).symm⟩
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let f : Z →ₜ* Fˣ :=
    ⟨kpTorusCenterDeterminant σ, by
      refine (GeneralLinear.determinantContinuous (R := F)).continuous.comp ?_
      exact D.continuous_projection.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let g : Fˣ →* Z := (kpTorusPowerSection σ H c n hA hσ).comp
    (MonoidHom.mulSingle (fun _ : Fin r => Fˣ) ⟨0, hr⟩)
  have hm : Continuous fun y : Fˣ => (Pi.mulSingle (⟨0, hr⟩ : Fin r) y : Fin r → Fˣ) :=
    continuous_mulSingle (A := fun _ : Fin r => Fˣ) _
  have hg : Continuous g := (continuous_kpTorusPowerSection σ H c hA hσ D hn).comp hm
  have hfg (y : Fˣ) : f (g y) = y ^ n := by
    change Matrix.GeneralLinearGroup.det (diagonalUnits (Pi.mulSingle ⟨0, hr⟩ y ^ n)) = y ^ n
    rw [det_diagonalUnits_eq_prod, ← Pi.mulSingle_pow, Finset.prod_pi_mulSingle']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hf : IsOpenMap f :=
    isOpenMap_of_comp_eq_pow f.toMonoidHom g hg hfg (localFieldPowerMapOpenAtOne_units n hn)
  have hker : f.toMonoidHom.ker ≤ (⟨ξ, hξc⟩ : Z →ₜ* ℂˣ).toMonoidHom.ker := by
    intro z hz
    change ξ z = 1
    change kpTorusCenterDeterminant σ z = 1 at hz
    obtain ⟨t, ht, hzt⟩ := exists_right_eq_of_mem_center σ H c n hσ hskew hA hrad z
    rw [kpTorusCenterDeterminant_apply, hzt, det_diagonalUnits_eq_prod] at hz
    obtain ⟨u, hu, hu1⟩ := exists_pow_eq_of_mem_torusScalarPowerSubgroup hr ht hz
    rw [hright z (kpTorusPowerSection σ H c n hA hσ u) (by
        rw [hzt, kpTorusPowerSection_apply_coe, NormalizedTwoCocycle.Extension.sectionMap_right,
          hu]),
      kpTorusPowerSection_eq_of_kpRootPowerCharacter σ H c n hσ hA ξ hroot hr u, hu1,
      Pi.mulSingle_one, map_one, map_one]
  exact exists_continuous_complex_character_of_isOpenMap f hf ⟨ξ, hξc⟩ hker

end LocalField

end Langlands.KazhdanPatterson
