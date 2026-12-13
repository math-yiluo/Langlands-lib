import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerLocalVanishing
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionProof
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-! # Moving a covered rank-two torus element one place at a time -/

noncomputable section

universe u

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (placeCompletion)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

namespace KPPlaceChain

variable {E ι : Type*} [Group E] (W : E → ℂ) (f : ι → E) (κ : ι → ℂ) (R : ι → E → Prop)

/-- If each condition `R i` is unchanged by right multiplication by the factors `f j` with
`j ≠ i`, it is unchanged by right multiplication by a product of such factors. -/
theorem iff_mul_prod_of_notMem (hR : ∀ i j, i ≠ j → ∀ g, R i (g * f j) ↔ R i g) {i : ι} :
    ∀ l : List ι, i ∉ l → ∀ g, R i (g * (l.map f).prod) ↔ R i g := by
  intro l
  induction l with
  | nil => intro _ g; simp
  | cons j l ih =>
    intro hi g
    rw [List.mem_cons, not_or] at hi
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ih hi.2, hR i j hi.1]

/-- **Moving one factor at a time.** Let `R i` be conditions on `E`, each unchanged by right
multiplication by the factors `f j` with `j ≠ i`. Suppose that `W (g f(i)) = κ(i) W(g)` whenever
both `g` and `g f(i)` satisfy `R i`. If `g` and `g ∏_{i ∈ l} f(i)` satisfy all the conditions
`R i` for `i` in a list `l` without repetitions, then `W (g ∏_{i ∈ l} f(i)) = ∏_{i ∈ l} κ(i) W(g)`.
The intermediate products satisfy the conditions at the remaining indices. -/
theorem apply_mul_prod_eq (hR : ∀ i j, i ≠ j → ∀ g, R i (g * f j) ↔ R i g) :
    ∀ l : List ι, l.Nodup →
      (∀ i ∈ l, ∀ g, R i g → R i (g * f i) → W (g * f i) = κ i * W g) →
      ∀ g, (∀ i ∈ l, R i g) → (∀ i ∈ l, R i (g * (l.map f).prod)) →
        W (g * (l.map f).prod) = (l.map κ).prod * W g := by
  intro l
  induction l with
  | nil => intro _ _ g _ _; simp
  | cons i l ih =>
    intro hl hstep g h₀ h₁
    rw [List.nodup_cons] at hl
    have hmem : i ∈ i :: l := List.mem_cons.mpr (Or.inl rfl)
    have hsplit : g * ((i :: l).map f).prod = g * f i * (l.map f).prod := by
      rw [List.map_cons, List.prod_cons, mul_assoc]
    have h₀' : ∀ j ∈ l, R j (g * f i) := fun j hj =>
      (hR j i (fun h => hl.1 (h ▸ hj)) g).mpr (h₀ j (List.mem_cons_of_mem i hj))
    have h₁' : ∀ j ∈ l, R j (g * f i * (l.map f).prod) := fun j hj => by
      rw [← hsplit]
      exact h₁ j (List.mem_cons_of_mem i hj)
    have hIH := ih hl.2 (fun j hj => hstep j (List.mem_cons_of_mem i hj)) (g * f i) h₀' h₁'
    have hRi : R i (g * f i) := by
      have h := h₁ i hmem
      rw [hsplit] at h
      exact (iff_mul_prod_of_notMem f R hR l hl.1 (g * f i)).mp h
    rw [hsplit, hIH, hstep i hmem g (h₀ i hmem) hRi, List.map_cons, List.prod_cons]
    ring

end KPPlaceChain

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {L : ∀ i, Subgroup (G i)} {A : Type*}
  [CommGroup A] (D : RestrictedProductCocycleData L A) [DecidableEq ι]

/-- Splitting off the components at finitely many places: the image of a restricted family `b`
is the product of the single-place insertions of its components at the places of a list `l`
without repetitions, times the image of a family `b'` that is one on `l` and agrees with `b`
elsewhere. -/
theorem exists_coverMap_eq_prod_mul_coverMap :
    ∀ l : List ι, l.Nodup → ∀ b : D.RestrictedLocalCovers,
      ∃ b' : D.RestrictedLocalCovers, (∀ i ∈ l, b' i = 1) ∧ (∀ i ∉ l, b' i = b i) ∧
        D.coverMap b = (l.map fun i => D.localEmbedding i (b i)).prod * D.coverMap b' := by
  intro l
  induction l with
  | nil =>
    intro _ b
    exact ⟨b, fun i hi => absurd hi List.not_mem_nil, fun _ _ => rfl, by simp⟩
  | cons i l ih =>
    intro hl b
    rw [List.nodup_cons] at hl
    let m := RestrictedProduct.mulSingle D.liftedLevel i (b i)
    let y := m⁻¹ * b
    have hyi : y i = 1 := by
      change (m i)⁻¹ * b i = 1
      rw [show m i = b i from RestrictedProduct.mulSingle_eq_same _ _ _, inv_mul_cancel]
    have hyj : ∀ j, j ≠ i → y j = b j := by
      intro j hj
      change (m j)⁻¹ * b j = b j
      rw [show m j = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ hj, inv_one, one_mul]
    obtain ⟨b', h1, h2, h3⟩ := ih hl.2 y
    refine ⟨b', fun j hj => ?_, fun j hj => ?_, ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · rw [h2 j hl.1, hyi]
      · exact h1 j hj
    · rw [List.mem_cons, not_or] at hj
      rw [h2 j hj.2, hyj j hj.1]
    · have hb : b = m * y := (mul_inv_cancel_left m b).symm
      have hmap : (l.map fun j => D.localEmbedding j (y j)) =
          l.map fun j => D.localEmbedding j (b j) := by
        apply List.map_congr_left
        intro j hj
        rw [hyj j (fun h => hl.1 (h ▸ hj))]
      have hm : D.coverMap m = D.localEmbedding i (b i) := rfl
      conv_lhs => rw [hb, map_mul]
      rw [h3, hmap, List.map_cons, List.prod_cons, mul_assoc, hm]

end RestrictedProductCocycleData

section Global

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)

/-- The finite root norm at `v` of a covered torus element does not change under right
multiplication by the image of a family that is one at `v`. -/
theorem kpRankTwoFiniteRootNorm_eq_of_eq_mul_coverMap (D : Datum)
    (g g' : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D) (y : D.RestrictedLocalCovers)
    (v : FinitePlace K) (hy : y (.inl v) = 1) (hg : g'.val = g.val * D.coverMap y) :
    kpRankTwoFiniteRootNorm D g' v = kpRankTwoFiniteRootNorm D g v := by
  obtain ⟨x, hx⟩ := D.coverMap_surjective g.val
  rw [kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs D (x * y) g' (by rw [map_mul, hx, hg]) v,
    kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs D x g hx v]
  congr 1
  change x (.inl v) * y (.inl v) = x (.inl v)
  rw [hy, mul_one]

/-- The finite root norm at `v` of a covered torus element, read through the evaluation of the
adelic diagonal entries at `v`. -/
theorem norm_kpAdeleEval_div_eq_kpRankTwoFiniteRootNorm (D : Datum)
    (g : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D) (v : FinitePlace K) :
    ‖finitePlaceCompletionRingEquiv v
        (kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D g.val :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0) /
          kpAdeleEval (.inl v) ((kpNumberFieldAdelicProjection D g.val :
            Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1))‖ =
      kpRankTwoFiniteRootNorm D g v := by
  obtain ⟨x, hx⟩ := D.coverMap_surjective g.val
  rw [kpRankTwoFiniteRootNorm_eq_kpRankTwoLocalRootAbs D x g hx v]
  have hev := kpAdelicGLEval_projection_coverMap (D := D) x (.inl v)
  rw [hx] at hev
  rw [← kpAdelicGLEval_apply_val, ← kpAdelicGLEval_apply_val, hev]
  rfl

/-- The off-diagonal entries of the projection of a covered torus element vanish. -/
theorem kpNumberFieldAdelicProjection_apply_eq_zero_of_ne (D : Datum)
    (g : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D) {i j : Fin 2} (hij : i ≠ j) :
    (kpNumberFieldAdelicProjection D g.val : Matrix (Fin 2) (Fin 2) (Adeles K)) i j = 0 := by
  obtain ⟨d, hd⟩ := g.property
  rw [← hd, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_ne _ hij]

open KPRankTwoWhittakerExtension in
/-- **Global torus equivariance from local equivariance.** Let `W` be a function on the rank-two
adelic cover and `χ` a character of `H̃_{n,𝔸}` (for `c = 0`), central in the covered torus.
Assume:
* `W` is genuine for a character `ε` of the coefficients on which `χ` agrees with `ε`;
* `W` is right invariant under, and `χ` trivial on, the lift of the product of the lifted levels
  away from a finite set `T₀` of places;
* at every finite place `v`, `W (g j_v(y)) = χ(j_v(y)) W(g)` for every local element `y` over a
  diagonal matrix of `n`-th powers and all covered torus elements `g` with
  `|g₀₀/g₁₁|_v ≤ C_v` and `|(g j_v(y))₀₀/(g j_v(y))₁₁|_v ≤ C_v`, where `j_v` is the insertion
  at `v`.

Then `W(h₁) = χ(h₁ h₂⁻¹) W(h₂)` for all covered torus elements `h₁`, `h₂` with trivial
archimedean projections, `h₁ h₂⁻¹ ∈ H̃_{n,𝔸}` and `|·₀₀/·₁₁|_v ≤ C_v` at every finite place. -/
theorem apply_eq_mul_apply_of_forall_localPowerTorus [DecidableEq (KTheory.NumberFieldPlace K)]
    (D : Datum)
    (hcomm : ∀ m ∈ kpPowerCenterPreimage D 0,
      ∀ x ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D, m * x = x * m)
    (W : D.cocycle.Extension → ℂ) (χ : kpPowerCenterPreimage D 0 →* ℂˣ)
    (ε : rootsOfUnity n K →* ℂˣ)
    (hχε : ∀ a, χ ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D 0 a⟩ = ε a)
    (hgen : ∀ a e, W (e * inl D.cocycle a) = ε a * W e)
    (C : FinitePlace K → ℝ)
    (hloc : ∀ (v : FinitePlace K) (y : (D.localCocycle (.inl v)).Extension)
      (hy : y ∈ localPowerTorus D (.inl v)) (g : D.cocycle.Extension)
      (hg : g ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D)
      (hg' : g * D.localEmbedding (.inl v) y ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D),
      kpRankTwoFiniteRootNorm D ⟨g, hg⟩ v ≤ C v →
      kpRankTwoFiniteRootNorm D ⟨_, hg'⟩ v ≤ C v →
      W (g * D.localEmbedding (.inl v) y) =
        χ ⟨_, localEmbedding_mem_kpPowerCenterPreimage D (.inl v) y hy⟩ * W g)
    (T₀ : Finset (KTheory.NumberFieldPlace K))
    (hWlev : ∀ y ∈ D.liftedLevelAway (T₀ : Set (KTheory.NumberFieldPlace K)), ∀ e, W (e * y) = W e)
    (hχlev : ∀ m : kpPowerCenterPreimage D 0,
      (m : D.cocycle.Extension) ∈ D.liftedLevelAway (T₀ : Set (KTheory.NumberFieldPlace K)) → χ m = 1)
    (h₁ h₂ : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D)
    (hf₁ : AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D h₁.val) = 1)
    (hf₂ : AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D h₂.val) = 1)
    (hd : (h₁ * h₂⁻¹).val ∈ kpPowerCenterPreimage D 0)
    (hreg : ∀ v, kpRankTwoFiniteRootNorm D h₁ v ≤ C v ∧ kpRankTwoFiniteRootNorm D h₂ v ≤ C v) :
    W h₁.val = χ ⟨_, hd⟩ * W h₂.val := by
  classical
  -- The character `χ`, extended by zero.
  let χ' : D.cocycle.Extension → ℂ := fun e =>
    if h : e ∈ kpPowerCenterPreimage D 0 then ((χ ⟨e, h⟩ : ℂˣ) : ℂ) else 0
  have hχ' : ∀ e (h : e ∈ kpPowerCenterPreimage D 0), χ' e = χ ⟨e, h⟩ := fun e h => by simp [χ', h]
  have hprod : ∀ l : List D.cocycle.Extension, (∀ x ∈ l, x ∈ kpPowerCenterPreimage D 0) →
      ∃ h : l.prod ∈ kpPowerCenterPreimage D 0, ((χ ⟨l.prod, h⟩ : ℂˣ) : ℂ) = (l.map χ').prod := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨Subgroup.one_mem _, ?_⟩
      have h1 : (⟨([] : List D.cocycle.Extension).prod, Subgroup.one_mem _⟩ :
          kpPowerCenterPreimage D 0) = 1 := rfl
      rw [h1, map_one, Units.val_one, List.map_nil, List.prod_nil]
    | cons x l ih =>
      intro hl
      obtain ⟨h, hχl⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
      have hx := hl x (List.mem_cons.mpr (Or.inl rfl))
      have hm : (x :: l).prod ∈ kpPowerCenterPreimage D 0 := by
        rw [List.prod_cons]
        exact mul_mem hx h
      refine ⟨hm, ?_⟩
      have hsplit : (⟨(x :: l).prod, hm⟩ : kpPowerCenterPreimage D 0) = ⟨x, hx⟩ * ⟨l.prod, h⟩ :=
        Subtype.ext List.prod_cons
      rw [hsplit, map_mul, Units.val_mul, hχl, List.map_cons, List.prod_cons, hχ' x hx]
  -- A restricted family over `d = h₁ h₂⁻¹`.
  have hdval : (h₁ * h₂⁻¹).val = h₁.val * h₂.val⁻¹ := rfl
  obtain ⟨b, hb⟩ := D.coverMap_surjective (h₁ * h₂⁻¹).val
  have hbP : ∀ i, b i ∈ localPowerTorus D i := fun i => mem_localPowerTorus_of_mem D _ hd b hb i
  have hdinf : AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D (h₁ * h₂⁻¹).val) = 1 := by
    rw [hdval, map_mul, map_inv, map_mul, map_inv, hf₁, hf₂, inv_one, mul_one]
  have hbinf : ∀ w, (b (.inr w)).right = 1 := by
    intro w
    apply Units.ext
    apply Matrix.ext
    intro i j
    have h := congrArg (fun g : Langlands.Global.InfiniteAdelicGL K 2 =>
      ((g : Matrix (Fin 2) (Fin 2) (NumberField.InfiniteAdeleRing K)) i j) w) hdinf
    change (kpNumberFieldAdelicProjection D (h₁ * h₂⁻¹).val i j).1 w = _ at h
    rw [← hb, kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply] at h
    change (D.coverMap b).right (.inr w) i j = _ at h
    rw [D.coverMap_right_apply] at h
    rw [h]
    simp only [Units.val_one, Matrix.one_apply]
    split_ifs <;> rfl
  -- The finite set of places where `b` leaves the levels, together with `T₀`.
  have hfin : {i | b i ∉ D.liftedLevel i}.Finite := Filter.eventually_cofinite.mp b.2
  obtain ⟨b', hb'1, hb'2, hbeq⟩ := D.exists_coverMap_eq_prod_mul_coverMap
    (T₀ ∪ hfin.toFinset).toList (Finset.nodup_toList _) b
  set T := T₀ ∪ hfin.toFinset with hT
  set f : KTheory.NumberFieldPlace K → D.cocycle.Extension := fun i => D.localEmbedding i (b i) with hf
  have hfP : ∀ i, f i ∈ kpPowerCenterPreimage D 0 := fun i =>
    localEmbedding_mem_kpPowerCenterPreimage D i (b i) (hbP i)
  have hfT : ∀ i, f i ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D := fun i =>
    kpPowerCenterPreimage_le_kpAdelicTorusPreimage D 0 (hfP i)
  obtain ⟨hPP, hχP⟩ := hprod (T.toList.map f) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact hfP i)
  have hk : D.coverMap b' ∈ D.liftedLevelAway (T₀ : Set (KTheory.NumberFieldPlace K)) := by
    refine D.mem_liftedLevelAway_iff.mpr ⟨b', fun i => ?_, fun i hi => hb'1 i ?_, rfl⟩
    · by_cases hi : i ∈ T
      · rw [hb'1 i (Finset.mem_toList.mpr hi)]
        exact (D.liftedLevel i).one_mem
      · rw [hb'2 i (fun h => hi (Finset.mem_toList.mp h))]
        by_contra hbi
        exact hi (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hbi))
    · exact Finset.mem_toList.mpr (Finset.mem_union_left _ hi)
  have hdPk : (h₁ * h₂⁻¹).val = (T.toList.map f).prod * D.coverMap b' := by
    rw [← hb]
    exact hbeq
  have hkP : D.coverMap b' ∈ kpPowerCenterPreimage D 0 := by
    have hkd : D.coverMap b' = ((T.toList.map f).prod)⁻¹ * (h₁ * h₂⁻¹).val := by
      rw [hdPk, inv_mul_cancel_left]
    rw [hkd]
    exact mul_mem (inv_mem hPP) hd
  have hχd : ((χ ⟨_, hd⟩ : ℂˣ) : ℂ) = (T.toList.map fun i => χ' (f i)).prod := by
    have hsplit : (⟨_, hd⟩ : kpPowerCenterPreimage D 0) =
        ⟨(T.toList.map f).prod, hPP⟩ * ⟨_, hkP⟩ := Subtype.ext hdPk
    rw [hsplit, map_mul, hχlev ⟨_, hkP⟩ hk, mul_one, hχP, List.map_map]
    rfl
  have h1eq : h₁.val = h₂.val * ((T.toList.map f).prod * D.coverMap b') := by
    rw [← hdPk, ← hcomm _ hd _ h₂.property, hdval, inv_mul_cancel_right]
  -- The conditions at the places of `T`.
  let R : KTheory.NumberFieldPlace K → D.cocycle.Extension → Prop := fun i g =>
    ∃ hg : g ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D,
      ∀ v : FinitePlace K, i = .inl v → kpRankTwoFiniteRootNorm D ⟨g, hg⟩ v ≤ C v
  have hR : ∀ i j, i ≠ j → ∀ g, R i (g * f j) ↔ R i g := by
    intro i j hij g
    constructor
    · rintro ⟨hg', hv⟩
      have hg : g ∈ kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D := by
        have h := mul_mem hg' (inv_mem (hfT j))
        rwa [mul_inv_cancel_right] at h
      refine ⟨hg, fun v hv' => ?_⟩
      have hne : (.inl v : KTheory.NumberFieldPlace K) ≠ j := by
        rw [← hv']
        exact hij
      rw [← kpRankTwoFiniteRootNorm_eq_of_eq_mul_coverMap D ⟨g, hg⟩ ⟨_, hg'⟩
        (RestrictedProduct.mulSingle D.liftedLevel j (b j)) v
        (RestrictedProduct.mulSingle_eq_of_ne _ _ hne) rfl]
      exact hv v hv'
    · rintro ⟨hg, hv⟩
      refine ⟨mul_mem hg (hfT j), fun v hv' => ?_⟩
      have hne : (.inl v : KTheory.NumberFieldPlace K) ≠ j := by
        rw [← hv']
        exact hij
      rw [kpRankTwoFiniteRootNorm_eq_of_eq_mul_coverMap D ⟨g, hg⟩ ⟨g * f j, mul_mem hg (hfT j)⟩
        (RestrictedProduct.mulSingle D.liftedLevel j (b j)) v
        (RestrictedProduct.mulSingle_eq_of_ne _ _ hne) rfl]
      exact hv v hv'
  have hstep : ∀ i ∈ T.toList, ∀ g, R i g → R i (g * f i) → W (g * f i) = χ' (f i) * W g := by
    intro i _ g hg hg'
    obtain ⟨hgT, hgv⟩ := hg
    obtain ⟨hgT', hgv'⟩ := hg'
    rcases i with v | w
    · rw [hχ' _ (hfP _)]
      exact hloc v (b (.inl v)) (hbP _) g hgT hgT' (hgv v rfl) (hgv' v rfl)
    · have hbw : b (.inr w) = inl _ (b (.inr w)).left :=
        NormalizedTwoCocycle.Extension.ext rfl (hbinf w)
      have hfw : f (.inr w) = inl D.cocycle (b (.inr w)).left := by
        change D.localEmbedding (.inr w) (b (.inr w)) = _
        rw [hbw, D.localEmbedding_inl]
        rfl
      have hχw : χ ⟨f (.inr w), hfP _⟩ = ε (b (.inr w)).left := by
        rw [← hχε]
        exact congrArg χ (Subtype.ext hfw)
      rw [hχ' _ (hfP _), hχw, hfw]
      exact hgen _ _
  have h₀ : ∀ i ∈ T.toList, R i h₂.val := fun i _ => ⟨h₂.property, fun v _ => (hreg v).2⟩
  have h₁' : ∀ i ∈ T.toList, R i (h₂.val * (T.toList.map f).prod) := by
    intro i hi
    have hmem : h₂.val * (T.toList.map f).prod ∈
        kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D :=
      mul_mem h₂.property (kpPowerCenterPreimage_le_kpAdelicTorusPreimage D 0 hPP)
    refine ⟨hmem, fun v hv => ?_⟩
    have hb'v : b' (.inl v) = 1 := hb'1 _ (hv ▸ hi)
    rw [← kpRankTwoFiniteRootNorm_eq_of_eq_mul_coverMap D ⟨_, hmem⟩ h₁ b' v hb'v
      (by rw [h1eq, mul_assoc])]
    exact (hreg v).1
  have hchain := KPPlaceChain.apply_mul_prod_eq W f (fun i => χ' (f i)) R hR T.toList
    (Finset.nodup_toList T) hstep h₂.val h₀ h₁'
  rw [hχd, h1eq, ← mul_assoc, hWlev _ hk, hchain]

end Global

end Langlands.KazhdanPatterson
