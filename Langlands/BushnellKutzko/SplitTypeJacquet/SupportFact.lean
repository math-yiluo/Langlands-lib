import Langlands.BushnellKutzko.SplitTypeJacquet.CutIdempotent
import Langlands.BushnellKutzko.SplitTypeJacquet.CutContraction
import Langlands.BushnellKutzko.SplitTypeJacquet.SupportFinite

/-! # The support of the intertwining of a separated split type

A separation of cuspidal layer labels across a cut confines the finite
intertwining to the coarse parabolic. Together with a centralizer double coset
description, this controls the upper-unipotent support at the cut contraction.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko.BlockIdempotent Langlands.GeneralLinear
  Langlands.Geometric

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uK uE uV uI uW

section IdempotentGroups

variable {A : Type*} [Ring A] {e : A}

/-- The unipotent radical of an idempotent meets its Levi subgroup trivially. -/
theorem eq_one_of_mem_upperGroup_of_mem_leviGroup {g : Aˣ} (hU : g ∈ upperGroup e)
    (hM : g ∈ leviGroup e) : g = 1 := by
  obtain ⟨h1, h2⟩ := sub_one_eq_of_mem_upperGroup hU
  have hM' : ((g : A) - 1) * e = e * ((g : A) - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hM]
  have : (g : A) - 1 = 0 := by rw [h1, ← hM', h2]
  exact Units.ext (sub_eq_zero.mp this)

theorem leviGroup_one_sub {g : Aˣ} (hM : g ∈ leviGroup e) : g ∈ leviGroup (1 - e) := by
  rw [mem_leviGroup] at hM ⊢
  rw [mul_sub, sub_mul, mul_one, one_mul, hM]

/-- An element of the opposite unipotent radical which is a product of a Levi element and an
element of the unipotent radical is trivial. -/
theorem eq_one_of_mem_lowerGroup_eq_mul (he : IsIdempotentElem e) {l m u : Aˣ}
    (hl : l ∈ lowerGroup e) (hm : m ∈ leviGroup e) (hu : u ∈ upperGroup e) (h : l = m * u) :
    l = 1 := by
  obtain ⟨-, hl2⟩ := sub_one_eq_of_mem_upperGroup hl
  obtain ⟨hu1, hu2⟩ := sub_one_eq_of_mem_upperGroup hu
  have hm' : (m : A) * e = e * m := hm
  have hle : e * (l : A) * (1 - e) = 0 := by
    have : e * (l : A) * (1 - e) = e * (1 - e) + e * (((l : A) - 1) * (1 - e)) := by
      noncomm_ring
    rw [this, hl2, mul_zero, add_zero, mul_one_sub_eq_zero he]
  have hmu : e * ((m : A) * u) * (1 - e) = m * ((u : A) - 1) := by
    have h1 : e * ((m : A) * u) * (1 - e) =
        m * (e * (1 - e) + e * ((u : A) - 1) - e * ((u : A) - 1) * e) := by
      rw [← mul_assoc e, ← hm']
      noncomm_ring
    rw [h1, mul_one_sub_eq_zero he, ← hu1, hu2]
    simp
  rw [h, Units.val_mul, hmu] at hle
  have hu' : (u : A) - 1 = 0 := by
    have := congrArg (fun z => ((m⁻¹ : Aˣ) : A) * z) hle
    simpa [← mul_assoc] using this
  have hu1' : u = 1 := Units.ext (sub_eq_zero.mp hu')
  rw [hu1', mul_one] at h
  subst h
  exact eq_one_of_mem_upperGroup_of_mem_leviGroup hl (leviGroup_one_sub hm)

end IdempotentGroups

section Entries

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type uV} [AddCommGroup V] [Module K V]
  (L : LatticeChain 𝒪[K] K V) {d : Fin L.period → ℕ}
  (b : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[K] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
  {ι : Type uI} [Fintype ι] [DecidableEq ι] (ν : ι ≃ Σ i : Fin L.period, Fin (d i))

omit [Fintype ι] [DecidableEq ι] in
theorem coordBasis_mem_lattice_zero (c : ι) : coordBasis L b hϖ ν c ∈ L.lattice 0 := by
  rw [coordBasis_apply]
  exact L.antitone (by positivity) (liftVec_mem L b (ν c))

/-- The entries of a matrix whose action through the adapted basis preserves `L_0` are
integral. -/
theorem entry_integral_of_preserves (x : GL ι K)
    (h : ∀ v ∈ L.lattice 0, (stdToAut L b hϖ ν x : Module.End K V) v ∈ L.lattice 0)
    (c c' : ι) : valuation K ((x : Matrix ι ι K) c' c) ≤ 1 := by
  have hv := h _ (coordBasis_mem_lattice_zero L b hϖ ν c)
  rw [coe_stdToAut, Matrix.toLin_self] at hv
  have hv' := (mem_lattice_iff_coord L b hϖ ν (Nat.zero_le _) _).mp (by exact_mod_cast hv) c'
  rw [map_sum] at hv'
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hv'
  exact hv'.1

end Entries


section CoarseLevi

variable {F : Type uF} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {blk : ι → ℕ} {j : ℕ}

/-- A coarse block diagonal matrix commutes with the diagonal indicator of the late indices. -/
theorem coarseM_mul_diagonal {d : GL ι F} (hd : d ∈ coarseM F blk j) :
    (d : Matrix ι ι F) * Matrix.diagonal (fun c => if j ≤ blk c then (1 : F) else 0) =
      Matrix.diagonal (fun c => if j ≤ blk c then (1 : F) else 0) * (d : Matrix ι ι F) := by
  obtain ⟨⟨A', D'⟩, hAD⟩ := hd
  have hent : ∀ p q, ¬ (j ≤ blk p ↔ j ≤ blk q) → (d : Matrix ι ι F) p q = 0 := by
    intro p q hpq
    by_cases hp : j ≤ blk p
    · have hq : ¬ j ≤ blk q := fun hq => hpq ⟨fun _ => hq, fun _ => hp⟩
      have h2 := congrArg (fun g : GL (Late blk j ⊕ Early blk j) F =>
        (g : Matrix (Late blk j ⊕ Early blk j) (Late blk j ⊕ Early blk j) F)
          (Sum.inl ⟨p, hp⟩) (Sum.inr ⟨q, hq⟩)) hAD
      simp only [coe_leviHom, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h2
      exact h2.symm
    · have hq : j ≤ blk q := by
        by_contra hq
        exact hpq ⟨fun h => absurd h hp, fun h => absurd h hq⟩
      have h2 := congrArg (fun g : GL (Late blk j ⊕ Early blk j) F =>
        (g : Matrix (Late blk j ⊕ Early blk j) (Late blk j ⊕ Early blk j) F)
          (Sum.inr ⟨p, hp⟩) (Sum.inl ⟨q, hq⟩)) hAD
      simp only [coe_leviHom, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h2
      exact h2.symm
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hpq : (j ≤ blk p ↔ j ≤ blk q)
  · by_cases hq : j ≤ blk q
    · simp [hq, hpq.mpr hq]
    · have hp : ¬ j ≤ blk p := fun h => hq (hpq.mp h)
      simp [hq, hp]
  · rw [hent p q hpq, zero_mul, mul_zero]

end CoarseLevi

section Coordinates

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  (𝓛 : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  (a : (𝓛.subfieldChain E hE).CuspidalLayerData) {m : ℕ} (hV : Module.finrank E V = m + 1)

local notation "L_E" => 𝓛.subfieldChain E hE
local notation "C" => centralizerChain φ hφ 𝓛 hE
local notation "a'" => transportLayerData φ hφ 𝓛 hE a

/-- An `E`-linear automorphism preserving `L_0`, together with its inverse, has a matrix in
`GL_{m+1}(𝔬_E)` in the coordinates of `centralizerToAut`. -/
theorem centralizerToAut_symm_mem_Kint (bE : (Module.End E V)ˣ)
    (hb : ∀ v ∈ 𝓛.lattice 0, (bE : Module.End E V) v ∈ 𝓛.lattice 0)
    (hb' : ∀ v ∈ 𝓛.lattice 0, ((bE⁻¹ : (Module.End E V)ˣ) : Module.End E V) v ∈ 𝓛.lattice 0) :
    (centralizerToAut φ hφ 𝓛 hE a hV).symm bE ∈ Kint E m := by
  set x := (centralizerToAut φ hφ 𝓛 hE a hV).symm bE with hx
  have hx1 : centralizerToAut φ hφ 𝓛 hE a hV x = bE := by rw [hx, MulEquiv.apply_symm_apply]
  have hx2 : centralizerToAut φ hφ 𝓛 hE a hV x⁻¹ = bE⁻¹ := by rw [map_inv, hx1]
  rw [mem_Kint_iff]
  refine ⟨fun r s => ?_, fun r s => ?_⟩
  · refine entry_integral_of_preserves (C) (a').basis (unif_irreducible (F := E))
      (layerEquivV hV (a')) x (fun v hv => ?_) s r
    change ((centralizerToAut φ hφ 𝓛 hE a hV x : (Module.End E V)ˣ) : Module.End E V) v ∈ _
    rw [hx1]
    exact hb v hv
  · refine entry_integral_of_preserves (C) (a').basis (unif_irreducible (F := E))
      (layerEquivV hV (a')) x⁻¹ (fun v hv => ?_) s r
    change ((centralizerToAut φ hφ 𝓛 hE a hV x⁻¹ : (Module.End E V)ˣ) : Module.End E V) v ∈ _
    rw [hx2]
    exact hb' v hv

/-- The layers before `j` are the blocks with coarse value `1` for the cut `e - j` of the reversed
block order. -/
theorem cutIndicator_eq_coarse {j : ℕ} (hje : j ≤ (C).period) (c : Fin (m + 1)) :
    cutIndicator (C) (layerEquivV hV (a')) j c =
      if 1 ≤ coarseBlock (layerShapeV hV (a')) ((C).period - j) c then 1 else 0 := by
  have hrev := layerEquiv_fstV hV (a') c
  have hlt : (blockIndex (layerShapeV hV (a')) c : ℕ) < (C).period :=
    (blockIndex (layerShapeV hV (a')) c).isLt
  have hval : (((layerEquivV hV (a')) c).1 : ℕ) =
      (C).period - 1 - (blockIndex (layerShapeV hV (a')) c : ℕ) := by
    rw [hrev, Fin.revPerm_apply, Fin.val_rev]
    change (C).period - ((blockIndex (layerShapeV hV (a')) c : ℕ) + 1) = _
    omega
  unfold cutIndicator coarseBlock InFirst
  rw [hval]
  by_cases h : (blockIndex (layerShapeV hV (a')) c : ℕ) < (C).period - j
  · have h1 : ¬ (C).period - 1 - (blockIndex (layerShapeV hV (a')) c : ℕ) < j := by omega
    simp only [h1, h, ↓reduceIte]
    rfl
  · have h1 : (C).period - 1 - (blockIndex (layerShapeV hV (a')) c : ℕ) < j := by omega
    simp only [h1, h, ↓reduceIte, le_refl]


/-- The image of a coarse block diagonal matrix for the cut `e - j` commutes with the cut
idempotent of `j`. -/
theorem relativeEndUnits_centralizerToAut_mem_leviGroup {j : ℕ} (hje : j ≤ (C).period)
    {d : GL (Fin (m + 1)) E}
    (hd : d ∈ coarseM E (coarseBlock (layerShapeV hV (a')) ((C).period - j)) 1) :
    relativeEndUnits E (centralizerToAut φ hφ 𝓛 hE a hV d) ∈
      leviGroup (cutF φ hφ 𝓛 hE a hV j) := by
  have hmat := coarseM_mul_diagonal hd
  have hind : (fun c => if 1 ≤ coarseBlock (layerShapeV hV (a')) ((C).period - j) c then (1 : E)
      else 0) = cutIndicator (C) (layerEquivV hV (a')) j := by
    funext c
    rw [cutIndicator_eq_coarse φ hφ 𝓛 hE a hV hje c]
  rw [hind] at hmat
  have hlin : ((centralizerToAut φ hφ 𝓛 hE a hV d : (Module.End E V)ˣ) : Module.End E V) *
      cutE φ hφ 𝓛 hE a hV j = cutE φ hφ 𝓛 hE a hV j *
        ((centralizerToAut φ hφ 𝓛 hE a hV d : (Module.End E V)ˣ) : Module.End E V) := by
    change ((stdToAut (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a')) d :
      (Module.End E V)ˣ) : Module.End E V) * cutIdem (C) (a').basis (unif_irreducible (F := E))
        (layerEquivV hV (a')) j = cutIdem (C) (a').basis (unif_irreducible (F := E))
        (layerEquivV hV (a')) j * ((stdToAut (C) (a').basis (unif_irreducible (F := E))
          (layerEquivV hV (a')) d : (Module.End E V)ˣ) : Module.End E V)
    rw [coe_stdToAut, cutIdem, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.toLin_mul, ← Matrix.toLin_mul, hmat]
  rw [mem_leviGroup]
  apply LinearMap.ext
  intro v
  exact LinearMap.congr_fun hlin v

/-- **Transport of an intertwiner of the inflation to the standard type.** Let `bE` intertwine the
inflation `a.inflation` with itself through `T`, in the convention of `IsIntertwinerAt`. Then,
with `y` the inverse of the matrix of `bE`, the transported map
`centralizerTensorEquiv ∘ T ∘ centralizerTensorEquiv⁻¹` satisfies
`T' ∘ stdType(x) = stdType(y x y⁻¹) ∘ T'` whenever `x` and `y x y⁻¹` lie in the unit group of the
standard order. -/
theorem stdType_intertwines_of_inflation (bE : (Module.End E V)ˣ)
    {T : PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ) →ₗ[ℂ]
      PiTensorProduct ℂ (fun i => Fin (a.dim i) → ℂ)}
    (hT : IsIntertwinerAt a.inflation bE T)
    (x : J0 E (blkOf (layerShapeV hV (a'))))
    (hx : ((centralizerToAut φ hφ 𝓛 hE a hV).symm bE)⁻¹ * (x : GL (Fin (m + 1)) E) *
      (((centralizerToAut φ hφ 𝓛 hE a hV).symm bE)⁻¹)⁻¹ ∈ J0 E (blkOf (layerShapeV hV (a'))))
    (w : (layerDatumV hV (a')).leviRep) :
    centralizerTensorEquiv φ hφ 𝓛 hE a hV (T ((centralizerTensorEquiv φ hφ 𝓛 hE a hV).symm
        (stdType (layerDatumV hV (a')) x w))) =
      stdType (layerDatumV hV (a')) ⟨_, hx⟩ (centralizerTensorEquiv φ hφ 𝓛 hE a hV
        (T ((centralizerTensorEquiv φ hφ 𝓛 hE a hV).symm w))) := by
  set Φ := centralizerTensorEquiv φ hφ 𝓛 hE a hV with hΦ
  set ψ := centralizerToAut φ hφ 𝓛 hE a hV with hψ
  have hX := centralizerToAut_mem φ hφ 𝓛 hE a hV x
  have hh := centralizerToAut_mem φ hφ 𝓛 hE a hV ⟨_, hx⟩
  have hconj : bE * ψ ((ψ.symm bE)⁻¹ * (x : GL (Fin (m + 1)) E) * ((ψ.symm bE)⁻¹)⁻¹) * bE⁻¹ =
      ψ x := by
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv]
    group
  have hmem : bE * ψ ((ψ.symm bE)⁻¹ * (x : GL (Fin (m + 1)) E) * ((ψ.symm bE)⁻¹)⁻¹) * bE⁻¹ ∈
      (L_E).unitFiltration 0 := by rw [hconj]; exact hX
  have key := hT ⟨_, hh⟩ hmem
  have h1 : Φ.symm (stdType (layerDatumV hV (a')) x w) = a.inflation ⟨_, hX⟩ (Φ.symm w) := by
    rw [LinearEquiv.symm_apply_eq]
    have := centralizerTensorEquiv_inflation φ hφ 𝓛 hE a hV x (Φ.symm w)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have h2 : (⟨ψ x, hX⟩ : (L_E).unitFiltration 0) = ⟨_, hmem⟩ :=
    Subtype.ext hconj.symm
  rw [h1, h2]
  have key' := LinearMap.congr_fun key (Φ.symm w)
  simp only [LinearMap.comp_apply] at key'
  rw [key']
  exact centralizerTensorEquiv_inflation φ hφ 𝓛 hE a hV ⟨_, hx⟩ _

/-- The chosen uniformizer of `E` as a unit. -/
def unifUnitE : Eˣ := Units.mk0 ((unif E : 𝒪[E]) : E) (uniformizer_ne_zero' (unif_irreducible (F := E)))

theorem subfieldUnits_comm_cutF (j : ℕ) (u : Eˣ) :
    ((subfieldUnits F E V u : (Module.End F V)ˣ) : Module.End F V) * cutF φ hφ 𝓛 hE a hV j =
      cutF φ hφ 𝓛 hE a hV j * ((subfieldUnits F E V u : (Module.End F V)ˣ) : Module.End F V) := by
  apply LinearMap.ext
  intro v
  change (u : E) • cutF φ hφ 𝓛 hE a hV j v = cutF φ hφ 𝓛 hE a hV j ((u : E) • v)
  rw [cutF_smul]

/-- The contraction `ζ_E = ϖ_E ε + (1 - ε)` of the cut `j`. -/
def zetaE (j : ℕ) : (Module.End F V)ˣ :=
  cutUnit (isIdempotentElem_cutF φ hφ 𝓛 hE a hV j) (subfieldUnits F E V unifUnitE)
    (subfieldUnits_comm_cutF φ hφ 𝓛 hE a hV j unifUnitE)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem preserves_of_mem_unitFiltration {g : (Module.End F V)ˣ} (hg : g ∈ 𝓛.unitFiltration 0)
    {v : V} (hv : v ∈ 𝓛.lattice 0) : (g : Module.End F V) v ∈ 𝓛.lattice 0 :=
  (LatticeChain.mem_order 𝓛).mp (𝓛.mem_unitFiltration_zero.mp hg).1 0 v hv

/-- **The support of the intertwining of a separated split type.** Let the factor classes of the
layers before `j` differ from those of the layers from `j` on, `j < e`. Let `J ⊆ U(𝔄)` contain
`U(𝔅)` and have the Iwahori factorization relative to the cut idempotent `ε`, and suppose every
element intertwining `ρ` lies in `J b J` for an `E`-linear `b` intertwining the inflation of the
layer factors. Then every `y` in the unipotent radical of `ε` with `ζ_E y ζ_E⁻¹ ∈ J` that
intertwines `ρ` lies in `J`. -/
theorem mem_of_mem_selfIntertwining {j : ℕ} (hje : j < (C).period)
    (hsep : ∀ i i' : Fin (L_E).period, (i : ℕ) < j → j ≤ (i' : ℕ) →
      a.factorClass i ≠ a.factorClass i')
    (J : Subgroup (Module.End F V)ˣ) (hJO : ∀ g ∈ J, g ∈ 𝓛.unitFiltration 0)
    (hUB : ∀ g : (Module.End E V)ˣ, g ∈ (L_E).unitFiltration 0 → relativeEndUnits E g ∈ J)
    (hfac : ∀ g ∈ J, ∃ u ∈ J ⊓ upperGroup (cutF φ hφ 𝓛 hE a hV j),
      ∃ m ∈ J ⊓ leviGroup (cutF φ hφ 𝓛 hE a hV j),
        ∃ l ∈ J ⊓ lowerGroup (cutF φ hφ 𝓛 hE a hV j), g = u * m * l)
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ J W)
    (hI : ∀ y ∈ (representationSelfIntertwining ρ : Set (Module.End F V)ˣ), ∃ j₁ ∈ J,
      ∃ bE : (Module.End E V)ˣ, Intertwines a.inflation a.inflation bE ∧
        ∃ j₂ ∈ J, y = j₁ * relativeEndUnits E bE * j₂)
    {y : (Module.End F V)ˣ} (hyU : y ∈ upperGroup (cutF φ hφ 𝓛 hE a hV j))
    (hyJ : zetaE φ hφ 𝓛 hE a hV j * y * (zetaE φ hφ 𝓛 hE a hV j)⁻¹ ∈ J)
    (hyI : y ∈ (representationSelfIntertwining ρ : Set (Module.End F V)ˣ)) : y ∈ J := by
  set ε := cutF φ hφ 𝓛 hE a hV j with hεdef
  have he : IsIdempotentElem ε := isIdempotentElem_cutF φ hφ 𝓛 hE a hV j
  set c : (Module.End F V)ˣ := subfieldUnits F E V unifUnitE with hcdef
  have hc := subfieldUnits_comm_cutF φ hφ 𝓛 hE a hV j unifUnitE
  set ζ := zetaE φ hφ 𝓛 hE a hV j with hζdef
  have hζL : ζ ∈ leviGroup ε := cutUnit_mem_leviGroup he c hc
  -- Step A: `y` and `y⁻¹` preserve `L_0`
  have hz : ζ * y * ζ⁻¹ ∈ upperGroup ε :=
    PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm hζL hyU
  obtain ⟨hY1, hY2⟩ := sub_one_eq_of_mem_upperGroup hz
  have hYO : ((ζ * y * ζ⁻¹ : (Module.End F V)ˣ) : Module.End F V) - 1 ∈ 𝓛.order :=
    sub_mem (𝓛.mem_unitFiltration_zero.mp (hJO _ hyJ)).1 (one_mem _)
  have e1 : ((ζ⁻¹ : (Module.End F V)ˣ) : Module.End F V) *
      (((ζ * y * ζ⁻¹ : (Module.End F V)ˣ) : Module.End F V) - 1) * (ζ : Module.End F V) =
        (y : Module.End F V) - 1 := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, mul_assoc, Units.inv_mul,
      Units.inv_mul_cancel_left]
  have hyval : (y : Module.End F V) - 1 = ((c⁻¹ : (Module.End F V)ˣ) : Module.End F V) *
      (((ζ * y * ζ⁻¹ : (Module.End F V)ˣ) : Module.End F V) - 1) :=
    e1.symm.trans (cutUnit_inv_conj_upper he c hc hY2 hY1.symm)
  have hcorner : ∀ v ∈ 𝓛.lattice 0, ((c⁻¹ : (Module.End F V)ˣ) : Module.End F V)
      ((((ζ * y * ζ⁻¹ : (Module.End F V)ˣ) : Module.End F V) - 1) v) ∈ 𝓛.lattice 0 := by
    intro v hv
    have h := inv_smul_corner_mem φ hφ 𝓛 hE a hV hje.le hYO hY2 hY1.symm hv
    convert h using 1
    rw [hcdef, ← map_inv, coe_subfieldUnits, subfieldEmbedding_apply, Units.val_inv_eq_inv_val]
    rfl
  have hyL : ∀ v ∈ 𝓛.lattice 0, (y : Module.End F V) v ∈ 𝓛.lattice 0 := by
    intro v hv
    have h1 : (y : Module.End F V) v = v + ((y : Module.End F V) - 1) v := by
      rw [LinearMap.sub_apply, Module.End.one_apply]; abel
    rw [h1, hyval, Module.End.mul_apply]
    exact add_mem hv (hcorner v hv)
  have hyL' : ∀ v ∈ 𝓛.lattice 0, ((y⁻¹ : (Module.End F V)ˣ) : Module.End F V) v ∈
      𝓛.lattice 0 := by
    intro v hv
    rw [val_inv_of_mem_upperGroup hyU, LinearMap.sub_apply, Module.End.one_apply, hyval,
      Module.End.mul_apply]
    exact sub_mem hv (hcorner v hv)
  -- Step B: the centralizer element
  obtain ⟨j₁, hj₁, bE, hbE, j₂, hj₂, hy⟩ := hI y hyI
  have hb : ∀ v ∈ 𝓛.lattice 0, (bE : Module.End E V) v ∈ 𝓛.lattice 0 := by
    intro v hv
    have e1 : relativeEndUnits E bE = j₁⁻¹ * y * j₂⁻¹ := by rw [hy]; group
    have h := congrArg (fun g : (Module.End F V)ˣ => (g : Module.End F V) v) e1
    change (bE : Module.End E V) v = _ at h
    rw [h, Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact preserves_of_mem_unitFiltration 𝓛 (hJO _ (J.inv_mem hj₁))
      (hyL _ (preserves_of_mem_unitFiltration 𝓛 (hJO _ (J.inv_mem hj₂)) hv))
  have hb' : ∀ v ∈ 𝓛.lattice 0, ((bE⁻¹ : (Module.End E V)ˣ) : Module.End E V) v ∈
      𝓛.lattice 0 := by
    intro v hv
    have e1 : relativeEndUnits E bE⁻¹ = j₂ * y⁻¹ * j₁ := by rw [map_inv, hy]; group
    have h := congrArg (fun g : (Module.End F V)ˣ => (g : Module.End F V) v) e1
    change ((bE⁻¹ : (Module.End E V)ˣ) : Module.End E V) v = _ at h
    rw [h, Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact preserves_of_mem_unitFiltration 𝓛 (hJO _ hj₂)
      (hyL' _ (preserves_of_mem_unitFiltration 𝓛 (hJO _ hj₁) hv))
  set ψ := centralizerToAut φ hφ 𝓛 hE a hV with hψ
  have hBK : ψ.symm bE ∈ Kint E m := centralizerToAut_symm_mem_Kint φ hφ 𝓛 hE a hV bE hb hb'
  -- Step C: the finite lemma
  obtain ⟨T, hT0⟩ := hbE
  have hT := isIntertwinerAt_of_space T
  set Φ := centralizerTensorEquiv φ hφ 𝓛 hE a hV with hΦ
  let T' : (layerDatumV hV (a')).leviRep →ₗ[ℂ] (layerDatumV hV (a')).leviRep :=
    Φ.toLinearMap ∘ₗ T.toLinearMap ∘ₗ Φ.symm.toLinearMap
  have hT'0 : T' ≠ 0 := by
    intro h0
    apply hT0
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    have := LinearMap.congr_fun h0 (Φ w)
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply] at this
    exact Φ.injective (this.trans (map_zero Φ).symm)
  have hdisj : ∀ i i' : Fin (layerDatumV hV (a')).shape.length, (i : ℕ) < (C).period - j →
      (C).period - j ≤ (i' : ℕ) →
        (layerDatumV hV (a')).blockLabel i ≠ (layerDatumV hV (a')).blockLabel i' :=
    fun i i' hi hi' => blockLabel_ne_of_separated φ hφ 𝓛 hE a hV hsep i i' hi hi'
  have hcoarse := mem_J0_coarse_of_intertwines (layerDatumV hV (a')) ((C).period - j) hdisj
    ((Kint E m).inv_mem hBK) T' hT'0 (fun x hx w =>
      stdType_intertwines_of_inflation φ hφ 𝓛 hE a hV bE hT x hx w)
  have hBc : ψ.symm bE ∈ J0 E (coarseBlock (layerShapeV hV (a')) ((C).period - j)) := by
    have := (J0 E (coarseBlock (layerShapeV hV (a')) ((C).period - j))).inv_mem hcoarse
    simpa using this
  -- Step D: decomposition and transport
  obtain ⟨l, hl, d, hd, u, hu, hlu⟩ := coarse_decomposition hBc
  have hbE : bE = ψ l * ψ d * ψ u := by
    rw [← map_mul, ← map_mul, ← hlu, MulEquiv.apply_symm_apply]
  have hrl : relativeEndUnits E (ψ l) ∈ J := hUB _ (centralizerToAut_mem φ hφ 𝓛 hE a hV ⟨l, hl⟩)
  have hru : relativeEndUnits E (ψ u) ∈ J := hUB _ (centralizerToAut_mem φ hφ 𝓛 hE a hV ⟨u, hu⟩)
  have hrd : relativeEndUnits E (ψ d) ∈ leviGroup ε :=
    relativeEndUnits_centralizerToAut_mem_leviGroup φ hφ 𝓛 hE a hV hje.le hd.2
  -- Step E: the double coset lemma
  have hdJ : relativeEndUnits E (ψ d) ∈ J := by
    refine mem_of_mem_doubleCoset hfac
      (fun m hm u hu => PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm hm hu)
      (fun m hm l hl => PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm
        (leviGroup_one_sub hm) hl)
      (fun u hu hm => eq_one_of_mem_upperGroup_of_mem_leviGroup hu hm)
      (fun l hl m hm u hu h => eq_one_of_mem_lowerGroup_eq_mul he hl hm hu h) hrd hyU
      (J.inv_mem (J.mul_mem hj₁ hrl)) (J.inv_mem (J.mul_mem hru hj₂)) ?_
    rw [hy, hbE, map_mul, map_mul]
    group
  rw [hy, hbE, map_mul, map_mul]
  exact J.mul_mem (J.mul_mem hj₁ (J.mul_mem (J.mul_mem hrl hdJ) hru)) hj₂

end Coordinates

end Langlands.BushnellKutzko.SplitTypeJacquet
