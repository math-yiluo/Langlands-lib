import Langlands.BushnellKutzko.MaximalOrderBetaExtension.FixedVectors
import Langlands.BushnellKutzko.RepresentationIntertwining

/-! # Intertwining an extension of a Heisenberg-type representation by a contracting element -/

noncomputable section

namespace Langlands.BushnellKutzko.MaximalOrderBetaExtension

universe uG uW

variable {G : Type uG} [Group G] {W : Type uW} [AddCommGroup W] [Module ℂ W]

section ConjIntertwiner

variable {K : Subgroup G}

/-- `T` intertwines `ρ^x : h ↦ ρ(x h x⁻¹)` with `ρ`: `T ∘ ρ(x h x⁻¹) = ρ(h) ∘ T` whenever both
`h` and `x h x⁻¹` lie in `K`. These are the underlying linear maps of `I_x(ρ, ρ)`. -/
def IsConjIntertwiner (ρ : Representation ℂ K W) (x : G) (T : W →ₗ[ℂ] W) : Prop :=
  ∀ h h' : K, (h' : G) = x * h * x⁻¹ → T ∘ₗ ρ h' = ρ h ∘ₗ T

variable {ρ : Representation ℂ K W} {x : G} {T : W →ₗ[ℂ] W}

theorem IsConjIntertwiner.apply (hT : IsConjIntertwiner ρ x T) {h h' : K}
    (hh : (h' : G) = x * h * x⁻¹) (w : W) : T (ρ h' w) = ρ h (T w) :=
  LinearMap.congr_fun (hT h h' hh) w

/-- The element of `I_x(ρ, ρ)` with underlying map `T`. -/
def IsConjIntertwiner.toIntertwiningSpace (hT : IsConjIntertwiner ρ x T) :
    intertwiningSpace ρ ρ x :=
  ⟨T, fun h => hT (intertwiningDomainIncl K K x h) (intertwiningDomainConj K K x h) rfl⟩

theorem IsConjIntertwiner.toIntertwiningSpace_toLinearMap (hT : IsConjIntertwiner ρ x T) :
    hT.toIntertwiningSpace.toLinearMap = T :=
  rfl

/-- The underlying map of an element of `I_x(ρ, ρ)` is a conjugation intertwiner. -/
theorem isConjIntertwiner_toLinearMap (f : intertwiningSpace ρ ρ x) :
    IsConjIntertwiner ρ x f.toLinearMap := by
  intro h h' hh
  have hd : (h : G) ∈ intertwiningDomain K K x := by
    refine mem_intertwiningDomain.mpr ⟨?_, h.property⟩
    rw [← hh]
    exact h'.property
  have hc : intertwiningDomainConj K K x ⟨h, hd⟩ = h' := Subtype.ext hh.symm
  have hi : intertwiningDomainIncl K K x ⟨h, hd⟩ = h := rfl
  have key := f.isIntertwining' ⟨h, hd⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hc, hi] at key
  exact key

theorem IsConjIntertwiner.toIntertwiningSpace_ne_zero (hT : IsConjIntertwiner ρ x T)
    (hT0 : T ≠ 0) : hT.toIntertwiningSpace ≠ 0 := fun h =>
  hT0 (congrArg Representation.IntertwiningMap.toLinearMap h)

/-- A nonzero conjugation intertwiner shows that `x` intertwines `ρ`. -/
theorem IsConjIntertwiner.mem_representationSelfIntertwining (hT : IsConjIntertwiner ρ x T)
    (hT0 : T ≠ 0) : x ∈ representationSelfIntertwining ρ :=
  ⟨hT.toIntertwiningSpace, hT.toIntertwiningSpace_ne_zero hT0⟩

/-- If `I_x(ρ, ρ)` is one-dimensional, every conjugation intertwiner is a multiple of a nonzero
one. -/
theorem IsConjIntertwiner.exists_eq_smul (hT : IsConjIntertwiner ρ x T) (hT0 : T ≠ 0)
    (hone : Module.finrank ℂ (intertwiningSpace ρ ρ x) = 1) {S : W →ₗ[ℂ] W}
    (hS : IsConjIntertwiner ρ x S) : ∃ c : ℂ, S = c • T := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (hT.toIntertwiningSpace_ne_zero hT0)).mp
    hone hS.toIntertwiningSpace
  exact ⟨c, (congrArg Representation.IntertwiningMap.toLinearMap hc).symm⟩

/-- A one-dimensional `I_x(ρ, ρ)` contains a nonzero conjugation intertwiner. -/
theorem exists_isConjIntertwiner_ne_zero
    (hone : Module.finrank ℂ (intertwiningSpace ρ ρ x) = 1) :
    ∃ T : W →ₗ[ℂ] W, IsConjIntertwiner ρ x T ∧ T ≠ 0 := by
  have : Nontrivial (intertwiningSpace ρ ρ x) := Module.nontrivial_of_finrank_eq_succ hone
  obtain ⟨f, hf⟩ := exists_ne (0 : intertwiningSpace ρ ρ x)
  exact ⟨f.toLinearMap, isConjIntertwiner_toLinearMap f,
    fun h => hf (Representation.IntertwiningMap.ext h)⟩

end ConjIntertwiner

/-- Conjugation `g ↦ d g d⁻¹` maps the upper part `J₁ ∩ U` and the Levi part `J₁ ∩ M` into
themselves, and conjugation `g ↦ d⁻¹ g d` maps the lower part `J₁ ∩ L` into itself. -/
structure IsContracting (J₁ L M U : Subgroup G) (d : G) : Prop where
  upper : ∀ u ∈ J₁ ⊓ U, d * u * d⁻¹ ∈ J₁ ⊓ U
  levi : ∀ m ∈ J₁ ⊓ M, d * m * d⁻¹ ∈ J₁ ⊓ M
  lower : ∀ l ∈ J₁ ⊓ L, d⁻¹ * l * d ∈ J₁ ⊓ L

section Heisenberg

variable {J₁ H₁ L M U : Subgroup G} {η : Representation ℂ J₁ W} {θ : H₁ →* ℂˣ} {d : G}
  {T : W →ₗ[ℂ] W}

namespace IsConjIntertwiner

theorem apply_upper (hT : IsConjIntertwiner η d T) (hd : IsContracting J₁ L M U d) (u : J₁)
    (hu : (u : G) ∈ U) (w : W) :
    η u (T w) = T (η ⟨d * u * d⁻¹, (hd.upper u ⟨u.property, hu⟩).1⟩ w) :=
  (hT.apply rfl w).symm

theorem apply_levi (hT : IsConjIntertwiner η d T) (hd : IsContracting J₁ L M U d) (m : J₁)
    (hm : (m : G) ∈ M) (w : W) :
    η m (T w) = T (η ⟨d * m * d⁻¹, (hd.levi m ⟨m.property, hm⟩).1⟩ w) :=
  (hT.apply rfl w).symm

theorem apply_lower (hT : IsConjIntertwiner η d T) (hd : IsContracting J₁ L M U d) (l : J₁)
    (hl : (l : G) ∈ L) (w : W) :
    T (η l w) = η ⟨d⁻¹ * l * d, (hd.lower l ⟨l.property, hl⟩).1⟩ (T w) :=
  hT.apply (by show (l : G) = d * (d⁻¹ * l * d) * d⁻¹; group) w

/-- Let `T` be a conjugation intertwiner of `η` at `d`, where `d` is contracting
(`IsContracting`). Then `T` preserves the vectors fixed by `J₁ ∩ U`. -/
theorem mem_fixedSubspace_upper (hT : IsConjIntertwiner η d T) (hd : IsContracting J₁ L M U d)
    {x : W} (hx : x ∈ fixedSubspace η U) : T x ∈ fixedSubspace η U := by
  rw [mem_fixedSubspace]
  intro u hu
  rw [hT.apply_upper hd u hu, hx _ (hd.upper u ⟨u.property, hu⟩).2]

/-- Let `T` be a conjugation intertwiner of `η` at a contracting `d`, and let
`J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` be an Iwahori-type factorization. The image under `T` of the
`J₁ ∩ U`-fixed vectors is stable under `J₁ ∩ M`. -/
theorem map_fixedSubspace_stable (hT : IsConjIntertwiner η d T) (hd : IsContracting J₁ L M U d)
    (hI : IsIwahoriFactorization J₁ L M U) (m : J₁) (hm : (m : G) ∈ M) (z : W)
    (hz : z ∈ (fixedSubspace η U).map T) : η m z ∈ (fixedSubspace η U).map T := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
  refine Submodule.mem_map.mpr ⟨_, fixedSubspace_stable η hI.conj_upper
    (⟨d * m * d⁻¹, (hd.levi m ⟨m.property, hm⟩).1⟩ : J₁) (hd.levi m ⟨m.property, hm⟩).2 hx, ?_⟩
  exact (hT.apply_levi hd m hm x).symm

variable [FiniteDimensional ℂ W]

/-- Let `W` be finite-dimensional, `η` a Heisenberg pair over `θ`, and
`J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type factorization with `θ` trivial on `H₁ ∩ U`. A
nonzero conjugation intertwiner `T` of `η` at a contracting `d` does not vanish on the
`J₁ ∩ U`-fixed vectors. -/
theorem exists_mem_fixedSubspace_upper_ne_zero (hT : IsConjIntertwiner η d T) (hT0 : T ≠ 0)
    (hd : IsContracting J₁ L M U d) (hη : IsHeisenbergPair H₁ J₁ η θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) :
    ∃ x ∈ fixedSubspace η U, T x ≠ 0 := by
  by_contra! h
  have := hη.irreducible
  have hspan := span_translates_eq_top η hI.decomp (fixedSubspace η U) le_rfl
    (fun m hm z hz => fixedSubspace_stable η hI.conj_upper m hm hz)
    (hη.fixedSubspace_ne_bot U hθU)
  apply hT0
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨l, hl, z, hz, rfl⟩
  rw [LinearMap.zero_apply, hT.apply_lower hd l hl, h z hz, map_zero]

/-- Under the hypotheses of `exists_mem_fixedSubspace_upper_ne_zero`, and with `θ` also trivial
on `H₁ ∩ L`, the operator `T` maps the `J₁ ∩ U`-fixed vectors onto themselves. -/
theorem map_fixedSubspace_upper_eq (hT : IsConjIntertwiner η d T) (hT0 : T ≠ 0)
    (hd : IsContracting J₁ L M U d) (hη : IsHeisenbergPair H₁ J₁ η θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) :
    (fixedSubspace η U).map T = fixedSubspace η U := by
  refine hη.eq_fixedSubspace_of_stable hI hθL hθU _ ?_ (hT.map_fixedSubspace_stable hd hI) ?_
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact hT.mem_fixedSubspace_upper hd hx
  · obtain ⟨x, hx, hTx⟩ := hT.exists_mem_fixedSubspace_upper_ne_zero hT0 hd hη hI hθU
    intro h0
    apply hTx
    have hmem : T x ∈ (fixedSubspace η U).map T := Submodule.mem_map_of_mem hx
    rw [h0] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem

/-- Let `W` be finite-dimensional, `η` a Heisenberg pair over `θ`, and
`J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type factorization with `θ` trivial on `H₁ ∩ L`. For a
nonzero conjugation intertwiner `T` of `η` at a contracting `d`, the projection onto the
`J₁ ∩ L`-fixed vectors does not kill the image of `T`. -/
theorem fixedProjection_comp_ne_zero (hT : IsConjIntertwiner η d T) (hT0 : T ≠ 0)
    (hd : IsContracting J₁ L M U d) (hη : IsHeisenbergPair H₁ J₁ η θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1) :
    hη.fixedProjection L hθL ∘ₗ T ≠ 0 := by
  intro h0
  have := hη.irreducible
  have hZ : LinearMap.range T ≠ ⊥ := fun h => hT0 (LinearMap.range_eq_bot.mp h)
  have hspan := span_translates_eq_top_of_stable η hI.decomp (LinearMap.range T)
    (fun u hu z hz => by
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
      rw [hT.apply_upper hd u hu]
      exact LinearMap.mem_range_self T _)
    (fun m hm z hz => by
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
      rw [hT.apply_levi hd m hm]
      exact LinearMap.mem_range_self T _)
    hZ
  apply hη.fixedProjection_ne_zero L hθL
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨l, hl, z, hz, rfl⟩
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
  have h1 := LinearMap.congr_fun (hη.fixedProjection_comp L hθL l hl) (T w)
  have h2 := LinearMap.congr_fun h0 w
  rw [LinearMap.comp_apply] at h1
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h2
  rw [LinearMap.zero_apply, h1, h2]

/-- Let `W` be finite-dimensional, `η` a Heisenberg pair over `θ` with `θ` trivial on `H₁ ∩ L`,
and `T` a conjugation intertwiner of `η` at a contracting `d`. The projection `π` onto the
`J₁ ∩ L`-fixed vectors satisfies `π T π = π T`. -/
theorem fixedProjection_apply_fixedProjection (hT : IsConjIntertwiner η d T)
    (hd : IsContracting J₁ L M U d) (hη : IsHeisenbergPair H₁ J₁ η θ)
    (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1) (w : W) :
    hη.fixedProjection L hθL (T (hη.fixedProjection L hθL w)) =
      hη.fixedProjection L hθL (T w) := by
  have key : (hη.fixedProjection L hθL ∘ₗ T) ∘ₗ hη.fixedProjection L hθL =
      hη.fixedProjection L hθL ∘ₗ T := by
    refine hη.comp_fixedProjection L hθL _ fun k hk => ?_
    ext v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hT.apply_lower hd k hk]
    exact LinearMap.congr_fun
      (hη.fixedProjection_comp L hθL _ (hd.lower k ⟨k.property, hk⟩).2) (T v)
  exact LinearMap.congr_fun key w

end IsConjIntertwiner

end Heisenberg

section Extension

variable {J₁ J H₁ L M U : Subgroup G} {θ : H₁ →* ℂˣ} {d : G} {T : W →ₗ[ℂ] W}

/-- The elements `g ∈ J ∩ d⁻¹Jd` for which `T ∘ κ(d g d⁻¹) = κ(g) ∘ T`. -/
def intertwinedSubgroup (κ : Representation ℂ J W) (d : G) (T : W →ₗ[ℂ] W) : Subgroup G where
  carrier := {g | ∃ (hg : g ∈ J) (hdg : d * g * d⁻¹ ∈ J),
    ∀ w, T (κ ⟨d * g * d⁻¹, hdg⟩ w) = κ ⟨g, hg⟩ (T w)}
  one_mem' := by
    refine ⟨J.one_mem, by simp, fun w => ?_⟩
    have h1 : ∀ h : d * 1 * d⁻¹ ∈ J, (⟨d * 1 * d⁻¹, h⟩ : J) = 1 := fun h =>
      Subtype.ext (by simp)
    rw [h1, show (⟨1, J.one_mem⟩ : J) = 1 from rfl, map_one, Module.End.one_apply,
      Module.End.one_apply]
  mul_mem' := by
    rintro a b ⟨ha, hda, hTa⟩ ⟨hb, hdb, hTb⟩
    have hdab : d * (a * b) * d⁻¹ ∈ J := by
      have := J.mul_mem hda hdb
      rwa [show d * a * d⁻¹ * (d * b * d⁻¹) = d * (a * b) * d⁻¹ by group] at this
    refine ⟨J.mul_mem ha hb, hdab, fun w => ?_⟩
    have e1 : (⟨d * (a * b) * d⁻¹, hdab⟩ : J) =
        (⟨d * a * d⁻¹, hda⟩ : J) * ⟨d * b * d⁻¹, hdb⟩ :=
      Subtype.ext (by show d * (a * b) * d⁻¹ = d * a * d⁻¹ * (d * b * d⁻¹); group)
    have e2 : (⟨a * b, J.mul_mem ha hb⟩ : J) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e1, e2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hTa, hTb]
  inv_mem' := by
    rintro a ⟨ha, hda, hTa⟩
    have hdai : d * a⁻¹ * d⁻¹ ∈ J := by
      have := J.inv_mem hda
      rwa [show (d * a * d⁻¹)⁻¹ = d * a⁻¹ * d⁻¹ by group] at this
    refine ⟨J.inv_mem ha, hdai, fun w => ?_⟩
    have e1 : (⟨d * a⁻¹ * d⁻¹, hdai⟩ : J) = (⟨d * a * d⁻¹, hda⟩ : J)⁻¹ :=
      Subtype.ext (by show d * a⁻¹ * d⁻¹ = (d * a * d⁻¹)⁻¹; group)
    have e2 : (⟨a⁻¹, J.inv_mem ha⟩ : J) = (⟨a, ha⟩ : J)⁻¹ := rfl
    rw [e1, e2]
    have h := hTa (κ (⟨d * a * d⁻¹, hda⟩ : J)⁻¹ w)
    rw [Representation.self_inv_apply] at h
    rw [h, Representation.inv_self_apply]

/-- If the intertwined subgroup contains `J ∩ d⁻¹Jd`, then `T` is a conjugation intertwiner for
`κ`. -/
theorem isConjIntertwiner_of_le_intertwinedSubgroup {κ : Representation ℂ J W}
    (h : intertwiningDomain J J d ≤ intertwinedSubgroup κ d T) : IsConjIntertwiner κ d T := by
  intro g g' hg'
  have hmem : (g : G) ∈ intertwiningDomain J J d := by
    refine mem_intertwiningDomain.mpr ⟨?_, g.property⟩
    rw [← hg']
    exact g'.property
  obtain ⟨_, hdg, hT⟩ := h hmem
  have e : (⟨d * g * d⁻¹, hdg⟩ : J) = g' := Subtype.ext hg'.symm
  ext w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← e]
  exact hT w

variable [FiniteDimensional ℂ W] (hle : J₁ ≤ J) (hnorm : ∀ g ∈ J, ∀ h ∈ J₁, g * h * g⁻¹ ∈ J₁)
  {κ : Representation ℂ J W}

include hnorm in
/-- Let `J` normalize `J₁ ≤ J`, and let `κ` be a representation of `J` on a finite-dimensional
space whose restriction `η` to `J₁` is a Heisenberg pair over `θ`, with `θ` trivial on `H₁ ∩ L`.
If `κ(J ∩ L)` fixes `η^{J₁ ∩ L}`, then the projection `π` onto `η^{J₁ ∩ L}` satisfies
`π (κ(y) w) = π w` for `y ∈ J ∩ L`. -/
theorem fixedProjection_apply_of_lower
    (hη : IsHeisenbergPair H₁ J₁ (κ.comp (Subgroup.inclusion hle)) θ)
    (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hκL : fixedSubspace (κ.comp (Subgroup.inclusion hle)) L ≤ fixedSubspace κ L)
    (y : J) (hy : (y : G) ∈ L) (w : W) :
    hη.fixedProjection L hθL (κ y w) = hη.fixedProjection L hθL w := by
  set π := hη.fixedProjection L hθL
  have hA : (π ∘ₗ κ y) ∘ₗ π = π ∘ₗ κ y := by
    refine hη.comp_fixedProjection L hθL _ fun k hk => ?_
    have hk' : (y : G) * k * (y : G)⁻¹ ∈ J₁ := hnorm y y.property k k.property
    let k' : J₁ := ⟨_, hk'⟩
    have hk'L : (k' : G) ∈ L := L.mul_mem (L.mul_mem hy hk) (L.inv_mem hy)
    have hrel : y * Subgroup.inclusion hle k = Subgroup.inclusion hle k' * y :=
      Subtype.ext (by show (y : G) * k = (y : G) * k * (y : G)⁻¹ * y; group)
    ext v
    change π (κ y (κ (Subgroup.inclusion hle k) v)) = π (κ y v)
    rw [← Module.End.mul_apply (κ y), ← map_mul, hrel, map_mul, Module.End.mul_apply]
    exact LinearMap.congr_fun (hη.fixedProjection_comp L hθL k' hk'L) (κ y v)
  have hB : ∀ v, κ y (π v) = π v := fun v => hκL (hη.fixedProjection_mem L hθL v) y hy
  have hC : ∀ v, π (π v) = π v := fun v =>
    hη.fixedProjection_eq_self L hθL (hη.fixedProjection_mem L hθL v)
  have h := LinearMap.congr_fun hA w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hB, hC] at h
  exact h.symm

omit [FiniteDimensional ℂ W] in
include hnorm in
/-- Let `J` normalize `J₁ ≤ J`, let `κ` be a representation of `J` with restriction `η` to `J₁`
(finite dimension is not needed here), and let `T ≠ 0` be a conjugation intertwiner of `η` at `d` with
`I_d(η, η)` one-dimensional. For `g ∈ J` with `y = d g d⁻¹ ∈ J`, the map `κ(g)⁻¹ T κ(y)` is again
a conjugation intertwiner for `η`, hence a multiple of `T`. -/
theorem IsConjIntertwiner.exists_comp_eq_smul
    (hT : IsConjIntertwiner (κ.comp (Subgroup.inclusion hle)) d T) (hT0 : T ≠ 0)
    (hone : Module.finrank ℂ (intertwiningSpace (κ.comp (Subgroup.inclusion hle))
      (κ.comp (Subgroup.inclusion hle)) d) = 1)
    (g y : J) (hy : (y : G) = d * g * d⁻¹) :
    ∃ c : ℂ, ∀ w, T (κ y w) = c • κ g (T w) := by
  have hS : IsConjIntertwiner (κ.comp (Subgroup.inclusion hle)) d (κ g⁻¹ ∘ₗ T ∘ₗ κ y) := by
    intro h h' hh
    have hk : (g : G) * h * (g : G)⁻¹ ∈ J₁ := hnorm g g.property h h.property
    have hk' : (y : G) * h' * (y : G)⁻¹ ∈ J₁ := hnorm y y.property h' h'.property
    let k : J₁ := ⟨_, hk⟩
    let k' : J₁ := ⟨_, hk'⟩
    have hkk : (k' : G) = d * k * d⁻¹ := by
      show (y : G) * h' * (y : G)⁻¹ = d * ((g : G) * h * (g : G)⁻¹) * d⁻¹
      rw [hy, hh]
      group
    have h1 : y * Subgroup.inclusion hle h' = Subgroup.inclusion hle k' * y :=
      Subtype.ext (by show (y : G) * h' = (y : G) * h' * (y : G)⁻¹ * y; group)
    have h2 : g⁻¹ * Subgroup.inclusion hle k = Subgroup.inclusion hle h * g⁻¹ :=
      Subtype.ext (by show (g : G)⁻¹ * ((g : G) * h * (g : G)⁻¹) = h * (g : G)⁻¹; group)
    ext w
    change κ g⁻¹ (T (κ y (κ (Subgroup.inclusion hle h') w))) =
      κ (Subgroup.inclusion hle h) (κ g⁻¹ (T (κ y w)))
    rw [← Module.End.mul_apply (κ y), ← map_mul, h1, map_mul, Module.End.mul_apply]
    have h3 := hT.apply hkk (κ y w)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h3
    rw [h3, ← Module.End.mul_apply (κ g⁻¹), ← map_mul, h2, map_mul, Module.End.mul_apply]
  obtain ⟨c, hc⟩ := hT.exists_eq_smul hT0 hone hS
  refine ⟨c, fun w => ?_⟩
  have h := LinearMap.congr_fun hc w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [← Representation.self_inv_apply κ g (T (κ y w)), h, map_smul]

omit [FiniteDimensional ℂ W] in
/-- If `T` is a conjugation intertwiner at `d` for the restriction `η` of `κ` to `J₁`, then the
elements of `J₁ ∩ d⁻¹J₁d` lie in the intertwined subgroup. -/
theorem IsConjIntertwiner.mem_intertwinedSubgroup
    (hT : IsConjIntertwiner (κ.comp (Subgroup.inclusion hle)) d T) {g : G} (hg : g ∈ J₁)
    (hdg : d * g * d⁻¹ ∈ J₁) : g ∈ intertwinedSubgroup κ d T :=
  ⟨hle hg, hle hdg, fun w => hT.apply (h := ⟨g, hg⟩) (h' := ⟨_, hdg⟩) rfl w⟩

include hnorm in
/-- In the situation of `IsConjIntertwiner.exists_comp_eq_smul`, with `W`
finite-dimensional, let `d` be contracting, `η` a
Heisenberg pair over `θ`, and `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type factorization with
`θ` trivial on `H₁ ∩ U`. Upper elements `g ∈ J ∩ U` with `d g d⁻¹ ∈ J ∩ U` lie in the intertwined
subgroup, provided `κ(J ∩ U)` fixes the `J₁ ∩ U`-fixed vectors. -/
theorem IsConjIntertwiner.mem_intertwinedSubgroup_of_upper
    (hT : IsConjIntertwiner (κ.comp (Subgroup.inclusion hle)) d T) (hT0 : T ≠ 0)
    (hone : Module.finrank ℂ (intertwiningSpace (κ.comp (Subgroup.inclusion hle))
      (κ.comp (Subgroup.inclusion hle)) d) = 1)
    (hd : IsContracting J₁ L M U d)
    (hη : IsHeisenbergPair H₁ J₁ (κ.comp (Subgroup.inclusion hle)) θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1)
    (hκU : fixedSubspace (κ.comp (Subgroup.inclusion hle)) U ≤ fixedSubspace κ U) {g : G}
    (hg : g ∈ J ⊓ U) (hdg : d * g * d⁻¹ ∈ J ⊓ U) : g ∈ intertwinedSubgroup κ d T := by
  refine ⟨hg.1, hdg.1, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hT.exists_comp_eq_smul hle hnorm hT0 hone ⟨g, hg.1⟩ ⟨_, hdg.1⟩ rfl
  obtain ⟨x, hx, hTx⟩ := hT.exists_mem_fixedSubspace_upper_ne_zero hT0 hd hη hI hθU
  have hc1 : c = 1 := by
    have h := hc x
    rw [hκU hx ⟨_, hdg.1⟩ hdg.2, hκU (hT.mem_fixedSubspace_upper hd hx) ⟨g, hg.1⟩ hg.2] at h
    exact (smul_left_injective ℂ hTx (show c • T x = (1 : ℂ) • T x by rw [one_smul]; exact h.symm))
  rw [hc w, hc1, one_smul]

include hnorm in
/-- In the situation of `IsConjIntertwiner.exists_comp_eq_smul`, with `W`
finite-dimensional, let `d` be contracting, `η` a
Heisenberg pair over `θ`, and `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type factorization with
`θ` trivial on `H₁ ∩ L`. Lower elements `g ∈ J ∩ L` with `d g d⁻¹ ∈ J ∩ L` lie in the intertwined
subgroup, provided `κ(J ∩ L)` fixes the `J₁ ∩ L`-fixed vectors. -/
theorem IsConjIntertwiner.mem_intertwinedSubgroup_of_lower
    (hT : IsConjIntertwiner (κ.comp (Subgroup.inclusion hle)) d T) (hT0 : T ≠ 0)
    (hone : Module.finrank ℂ (intertwiningSpace (κ.comp (Subgroup.inclusion hle))
      (κ.comp (Subgroup.inclusion hle)) d) = 1)
    (hd : IsContracting J₁ L M U d)
    (hη : IsHeisenbergPair H₁ J₁ (κ.comp (Subgroup.inclusion hle)) θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hκL : fixedSubspace (κ.comp (Subgroup.inclusion hle)) L ≤ fixedSubspace κ L) {g : G}
    (hg : g ∈ J ⊓ L) (hdg : d * g * d⁻¹ ∈ J ⊓ L) : g ∈ intertwinedSubgroup κ d T := by
  refine ⟨hg.1, hdg.1, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hT.exists_comp_eq_smul hle hnorm hT0 hone ⟨g, hg.1⟩ ⟨_, hdg.1⟩ rfl
  set π := hη.fixedProjection L hθL
  have hP : ∀ v, π (T v) = c • π (T v) := by
    intro v
    have h1 : π (T (κ ⟨_, hdg.1⟩ v)) = π (T v) := by
      rw [← hT.fixedProjection_apply_fixedProjection hd hη hθL,
        fixedProjection_apply_of_lower hle hnorm hη hθL hκL ⟨_, hdg.1⟩ hdg.2,
        hT.fixedProjection_apply_fixedProjection hd hη hθL]
    have h2 : π (T (κ ⟨_, hdg.1⟩ v)) = c • π (T v) := by
      rw [hc v, map_smul, fixedProjection_apply_of_lower hle hnorm hη hθL hκL ⟨g, hg.1⟩ hg.2]
    exact h1.symm.trans h2
  have hc1 : c = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, π (T v) ≠ 0 := by
      by_contra! h
      exact hT.fixedProjection_comp_ne_zero hT0 hd hη hI hθL (LinearMap.ext h)
    exact smul_left_injective ℂ hv
      (show c • π (T v) = (1 : ℂ) • π (T v) by rw [one_smul]; exact (hP v).symm)
  rw [hc w, hc1, one_smul]

include hnorm in
/-- Torus elements. In the situation of `IsConjIntertwiner.exists_comp_eq_smul`, with `W`
finite-dimensional, let `d` be
contracting, `η` a Heisenberg pair over `θ`, and `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` an Iwahori-type
factorization with `θ` trivial on `H₁ ∩ L` and `H₁ ∩ U`. Then every `δ ∈ J ∩ M` commuting with `d`
and with `δ^e ∈ J₁` for some `e` prime to `dim W` lies in the intertwined subgroup. The scalar
`c` with `T κ(δ) = c κ(δ) T` satisfies `c^e = 1` and, comparing determinants on the
`J₁ ∩ U`-fixed vectors, `c^{dim} = 1`. -/
theorem IsConjIntertwiner.mem_intertwinedSubgroup_of_torus
    (hT : IsConjIntertwiner (κ.comp (Subgroup.inclusion hle)) d T) (hT0 : T ≠ 0)
    (hone : Module.finrank ℂ (intertwiningSpace (κ.comp (Subgroup.inclusion hle))
      (κ.comp (Subgroup.inclusion hle)) d) = 1)
    (hd : IsContracting J₁ L M U d)
    (hη : IsHeisenbergPair H₁ J₁ (κ.comp (Subgroup.inclusion hle)) θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) {δ : G} (hδ : δ ∈ J ⊓ M) (hcomm : d * δ = δ * d)
    {e : ℕ} (he : e.Coprime (Module.finrank ℂ W)) (hδe : δ ^ e ∈ J₁) :
    δ ∈ intertwinedSubgroup κ d T := by
  have hdδ : d * δ * d⁻¹ = δ := by rw [hcomm, mul_inv_cancel_right]
  let δJ : J := ⟨δ, hδ.1⟩
  have hdδJ : d * δ * d⁻¹ ∈ J := by rw [hdδ]; exact hδ.1
  obtain ⟨c, hc⟩ := hT.exists_comp_eq_smul hle hnorm hT0 hone δJ ⟨_, hdδJ⟩ rfl
  have hyδ : (⟨d * δ * d⁻¹, hdδJ⟩ : J) = δJ := Subtype.ext hdδ
  rw [hyδ] at hc
  -- `c ^ e = 1`
  have hpow : ∀ k : ℕ, ∀ w, T (κ (δJ ^ k) w) = c ^ k • κ (δJ ^ k) (T w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ δJ k, pow_succ c k, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih,
        hc, map_smul, smul_smul]
  have hce : c ^ e = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, T w ≠ 0 := by
      by_contra! h
      exact hT0 (LinearMap.ext h)
    have hcomm' : d * δ ^ e * d⁻¹ = δ ^ e := by
      rw [(Commute.pow_right (show Commute d δ from hcomm) e).eq, mul_inv_cancel_right]
    have hδeJ : δJ ^ e = Subgroup.inclusion hle ⟨δ ^ e, hδe⟩ :=
      Subtype.ext (by simp [δJ])
    have h1 := hT.apply (h := ⟨δ ^ e, hδe⟩) (h' := ⟨δ ^ e, hδe⟩) hcomm'.symm w
    rw [MonoidHom.comp_apply, ← hδeJ] at h1
    have h2 := hpow e w
    rw [h1] at h2
    have hne : κ (δJ ^ e) (T w) ≠ 0 := by
      intro h0
      apply hw
      rw [← Representation.inv_self_apply κ (δJ ^ e) (T w), h0, map_zero]
    exact smul_left_injective ℂ hne
      (show c ^ e • κ (δJ ^ e) (T w) = (1 : ℂ) • κ (δJ ^ e) (T w) by rw [one_smul]; exact h2.symm)
  -- `c ^ dim X₊ = 1`
  set X := fixedSubspace (κ.comp (Subgroup.inclusion hle)) U
  have hTX : ∀ x ∈ X, T x ∈ X := fun x hx => hT.mem_fixedSubspace_upper hd hx
  have hDX : ∀ x ∈ X, κ δJ x ∈ X := by
    intro x hx
    rw [mem_fixedSubspace]
    intro u hu
    have hu' : (δ⁻¹ * u * δ : G) ∈ J₁ := by
      have := hnorm δ⁻¹ (J.inv_mem hδ.1) u u.property
      rwa [inv_inv] at this
    let u' : J₁ := ⟨_, hu'⟩
    have hu'U : (u' : G) ∈ U := hI.conj_upper δ hδ.2 u hu
    have hrel : Subgroup.inclusion hle u = δJ * Subgroup.inclusion hle u' * δJ⁻¹ :=
      Subtype.ext (by show (u : G) = δ * (δ⁻¹ * u * δ) * δ⁻¹; group)
    change κ (Subgroup.inclusion hle u) (κ δJ x) = κ δJ x
    rw [hrel, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Representation.inv_self_apply]
    congr 1
    exact hx u' hu'U
  let Tp : X →ₗ[ℂ] X := T.restrict hTX
  let Dp : X →ₗ[ℂ] X := (κ δJ).restrict hDX
  have hrel : Tp ∘ₗ Dp = c • (Dp ∘ₗ Tp) := by
    ext x
    exact hc x
  have hTu : IsUnit Tp := by
    rw [LinearMap.isUnit_iff_range_eq_top, eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ X.map T := by
      rw [hT.map_fixedSubspace_upper_eq hT0 hd hη hI hθL hθU]
      exact hx
    obtain ⟨x', hx'X, rfl⟩ := Submodule.mem_map.mp hx'
    exact ⟨⟨x', hx'X⟩, rfl⟩
  have hDu : IsUnit Dp := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hx⟩ h0
    have h0' : κ δJ x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h0)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change x = 0
    rw [← Representation.inv_self_apply κ δJ x, h0', map_zero]
  have hdet := congrArg LinearMap.det hrel
  rw [LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_comp] at hdet
  have hTd := (LinearMap.isUnit_iff_isUnit_det Tp).mp hTu
  have hDd := (LinearMap.isUnit_iff_isUnit_det Dp).mp hDu
  have hcn : c ^ Module.finrank ℂ X = 1 := by
    have hne : LinearMap.det Tp * LinearMap.det Dp ≠ 0 := (hTd.mul hDd).ne_zero
    have h' : (c ^ Module.finrank ℂ X) * (LinearMap.det Tp * LinearMap.det Dp) =
        1 * (LinearMap.det Tp * LinearMap.det Dp) := by
      rw [one_mul]
      conv_rhs => rw [hdet]
      rw [mul_comm (LinearMap.det Dp) (LinearMap.det Tp)]
    exact mul_right_cancel₀ hne h'
  -- combine
  have hdvd : Module.finrank ℂ X ∣ Module.finrank ℂ W :=
    Dvd.intro _ (hη.finrank_fixedSubspace_mul U hθU)
  have hcop : e.Coprime (Module.finrank ℂ X) := Nat.Coprime.coprime_dvd_right hdvd he
  have hc1 : c = 1 := by
    have h := pow_gcd_eq_one.mpr ⟨hce, hcn⟩
    rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at h
  refine ⟨hδ.1, hdδJ, fun w => ?_⟩
  rw [hyδ, hc w, hc1, one_smul]

/-- The union of the four sets of elements handled above: the elements of `J₁ ∩ d⁻¹J₁d`, the
upper elements `g ∈ J ∩ U` with `d g d⁻¹ ∈ J ∩ U`, the lower elements `g ∈ J ∩ L` with
`d g d⁻¹ ∈ J ∩ L`, and the torus elements of `J ∩ M` commuting with `d` some power of which, with
exponent prime to `n`, lies in `J₁`. The main theorem assumes that `J ∩ d⁻¹Jd` lies in the
subgroup generated by this set. -/
def contractingGenerators (J₁ J L M U : Subgroup G) (d : G) (n : ℕ) : Set G :=
  {g | g ∈ J₁ ∧ d * g * d⁻¹ ∈ J₁} ∪ {g | g ∈ J ⊓ U ∧ d * g * d⁻¹ ∈ J ⊓ U} ∪
    {g | g ∈ J ⊓ L ∧ d * g * d⁻¹ ∈ J ⊓ L} ∪
    {g | g ∈ J ⊓ M ∧ d * g = g * d ∧ ∃ e : ℕ, e.Coprime n ∧ g ^ e ∈ J₁}

include hnorm in
/-- **A contracting element intertwines the extension.** Let `κ` be a representation of `J` on a
finite-dimensional space `W` whose restriction `η` to the normal subgroup `J₁` is of Heisenberg
type over `θ`, and let `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` be an Iwahori-type factorization with `θ`
trivial on `H₁ ∩ L` and `H₁ ∩ U`. Let `d` contract `J₁ ∩ U` and `J₁ ∩ M` (and `d⁻¹` contract
`J₁ ∩ L`) with `I_d(η, η)` one-dimensional. If `κ(J ∩ U)` fixes `η^{J₁ ∩ U}`, `κ(J ∩ L)` fixes
`η^{J₁ ∩ L}`, and `J ∩ d⁻¹Jd` lies in the subgroup generated by `contractingGenerators` with
`n = dim W`, then `d` intertwines `κ`. -/
theorem mem_representationSelfIntertwining_of_isContracting
    (hη : IsHeisenbergPair H₁ J₁ (κ.comp (Subgroup.inclusion hle)) θ)
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) (hd : IsContracting J₁ L M U d)
    (hone : Module.finrank ℂ (intertwiningSpace (κ.comp (Subgroup.inclusion hle))
      (κ.comp (Subgroup.inclusion hle)) d) = 1)
    (hκU : fixedSubspace (κ.comp (Subgroup.inclusion hle)) U ≤ fixedSubspace κ U)
    (hκL : fixedSubspace (κ.comp (Subgroup.inclusion hle)) L ≤ fixedSubspace κ L)
    (hgen : intertwiningDomain J J d ≤
      Subgroup.closure (contractingGenerators J₁ J L M U d (Module.finrank ℂ W))) :
    d ∈ representationSelfIntertwining κ := by
  obtain ⟨T, hT, hT0⟩ := exists_isConjIntertwiner_ne_zero hone
  have hgood : intertwiningDomain J J d ≤ intertwinedSubgroup κ d T := by
    refine hgen.trans ((Subgroup.closure_le _).mpr ?_)
    rintro g (((⟨hg, hdg⟩ | ⟨hg, hdg⟩) | ⟨hg, hdg⟩) | ⟨hg, hcomm, e, he, hge⟩)
    · exact hT.mem_intertwinedSubgroup hle hg hdg
    · exact hT.mem_intertwinedSubgroup_of_upper hle hnorm hT0 hone hd hη hI hθU hκU hg hdg
    · exact hT.mem_intertwinedSubgroup_of_lower hle hnorm hT0 hone hd hη hI hθL hκL hg hdg
    · exact hT.mem_intertwinedSubgroup_of_torus hle hnorm hT0 hone hd hη hI hθL hθU hg hcomm he
        hge
  exact (isConjIntertwiner_of_le_intertwinedSubgroup hgood).mem_representationSelfIntertwining hT0

end Extension

end Langlands.BushnellKutzko.MaximalOrderBetaExtension
