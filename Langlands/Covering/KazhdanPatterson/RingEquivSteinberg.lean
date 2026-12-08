import Langlands.Covering.KazhdanPatterson.SteinbergFieldMap
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Covering.KazhdanPatterson.AdelicDiagonal

/-! # Steinberg covers along ring isomorphisms of fields

A ring homomorphism `f : F →+* F'` of fields induces a homomorphism of Steinberg groups for any
Steinberg presentation datum, sending each root generator `x_α(t)` to `x_α(f t)`; a ring
isomorphism induces an isomorphism. In type `A` this map lies over the change of coefficients
of the special linear group. For a ring isomorphism `e : F ≃+* F'`, a character `ψ'` of the
Steinberg kernel over `F'` and the character `ψ` over `F` that it induces, the
Kazhdan–Patterson covers of `GL_{r+1}` built from `ψ` and `ψ'` are isomorphic over the change of
coefficients of `GL_{r+1}` and of the roots of unity.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.SteinbergGroup

universe w u v

variable {ι : Type w} {F : Type u} {F' : Type v} [Field F] [Field F']
  (D : SteinbergPresentationData ι)

/-- The root generators over `F'`, precomposed with a ring homomorphism `F →+* F'`, satisfy the
Steinberg relations over `F`. -/
theorem satisfiesSteinbergRelations_ringHom (f : F →+* F') :
    D.SatisfiesSteinbergRelations (fun α (t : F) => rootGenerator (F := F') D α (f t)) := by
  obtain ⟨hadd, hrel⟩ := rootGenerator_satisfiesSteinbergRelations (F := F') D
  refine ⟨fun α s t => by simp only [hadd, map_add], ?_⟩
  revert hrel
  unfold SteinbergPresentationData.weylWord SteinbergPresentationData.commutatorProduct
  generalize D.rank = k
  cases k with
  | one =>
    intro hrel α a u
    have h := hrel α (Units.map f.toMonoidHom a) (f u)
    simp only [Units.coe_map, Units.val_neg] at h
    simp only [Units.val_neg, map_neg, map_inv₀, map_mul, map_zpow₀]
    exact h
  | atLeastTwo =>
    intro hrel α β h t u
    rw [hrel α β h (f t) (f u)]
    congr 1
    apply List.map_congr_left
    intro term _
    simp only [SteinbergCommTerm.parameter, map_mul, map_pow, map_intCast]

/-- The homomorphism of Steinberg groups induced by a ring homomorphism of fields. -/
def map (f : F →+* F') : SteinbergGroup F D →* SteinbergGroup F' D :=
  fieldMap D f

@[simp]
theorem map_rootGenerator (f : F →+* F') (α : ι) (t : F) :
    map D f (rootGenerator D α t) = rootGenerator D α (f t) :=
  evaluate_rootGenerator _ _ _ _ _

theorem map_comp {F'' : Type*} [Field F''] (f : F →+* F') (g : F' →+* F'') :
    (map D g).comp (map D f) = map D (g.comp f) :=
  hom_ext D fun α t => by simp

theorem map_id : map D (RingHom.id F) = MonoidHom.id (SteinbergGroup F D) :=
  hom_ext D fun α t => by simp

theorem map_torusDefect (f : F →+* F') (α : ι) (a b : Fˣ) :
    map D f (torusDefect D α a b) =
      torusDefect D α (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  simp only [torusDefect, SteinbergPresentationData.map_torusDefectWord, map_rootGenerator]
  simp only [SteinbergPresentationData.torusDefectWord, SteinbergPresentationData.torusWord,
    SteinbergPresentationData.weylWord, Units.coe_map, Units.val_mul,
    Units.val_neg, Units.val_one, map_neg, map_inv₀, map_mul, map_one]
  all_goals rfl

/-- The isomorphism of Steinberg groups induced by a ring isomorphism of fields. -/
def congr (e : F ≃+* F') : SteinbergGroup F D ≃* SteinbergGroup F' D :=
  MonoidHom.toMulEquiv (map D e.toRingHom) (map D e.symm.toRingHom)
    (hom_ext D fun α t => by simp)
    (hom_ext D fun α t => by simp)

@[simp]
theorem congr_apply (e : F ≃+* F') (x : SteinbergGroup F D) :
    congr D e x = map D e.toRingHom x := rfl

@[simp]
theorem congr_symm_apply (e : F ≃+* F') (x : SteinbergGroup F' D) :
    (congr D e).symm x = map D e.symm.toRingHom x := rfl

end Langlands.Covering.BrylinskiDeligne.SteinbergGroup

namespace Langlands.GroupExtensionPushout.Section

open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

universe u v w

variable {W : Type w} {G A : Type u} {H B : Type v} [Group W] [Group G] [Group H] [CommGroup A]
  [CommGroup B] {q : W →* G} (s : Section q) (ρ : q.ker →* A) (hc : q.ker ≤ Subgroup.center W)
  (σ : CentralTwoCocycle H B) (fA : A →* B) (j : G →* H) (f : W →* σ.Extension)
  (hf : ∀ w, (f w).right = j (q w)) (hk : ∀ k : q.ker, f k.val = inl σ (fA (ρ k)))

/-- The cochain from a homomorphism to a central extension with the prescribed base map and
kernel map, for a coefficient homomorphism `fA`. -/
def centralPushoutMapDataOf :
    NormalizedTwoCocycle.MapData (s.centralCocycle ρ hc) σ fA j where
  cochain x := (f (s x)).left
  equivariant _ _ := rfl
  compatible x y := by
    let k := s.factorKernel x y
    have hm : s x * s y = k.val * s (x * y) := by
      change s x * s y = (s x * s y * (s (x * y))⁻¹) * s (x * y)
      rw [inv_mul_cancel_right]
    have hh := congrArg (fun t => (f t).left) hm
    rw [map_mul, map_mul, hk] at hh
    change (f (s x)).left * (f (s y)).left * σ ((f (s x)).right, (f (s y)).right) =
      fA (ρ k) * (f (s (x * y))).left * σ (1, (f (s (x * y))).right) at hh
    rw [hf, hf, s.map_apply, s.map_apply, NormalizedTwoCocycle.one_left, mul_one] at hh
    exact hh.symm

end Langlands.GroupExtensionPushout.Section

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle (MapData)

attribute [local instance] trivialCoefficientAction

universe u₁ u₂ u₃ u₄ u₅ u₆

variable {G : Type u₁} {A : Type u₂} {H : Type u₃} {B : Type u₄} {G₀ : Type u₅} {H₀ : Type u₆}
  [Group G] [CommGroup A] [Group H] [CommGroup B] [Group G₀] [Group H₀]
  {c : CentralTwoCocycle G A} {d : CentralTwoCocycle H B} {f : A →* B} {φ : G →* H}

/-- Cochain data pulled back along homomorphisms commuting with the base maps. -/
def pullbackMapData (m : MapData c d f φ) (j : G₀ →* G) (j' : H₀ →* H) (ψ : G₀ →* H₀)
    (hj : ∀ g, φ (j g) = j' (ψ g)) :
    MapData (c.pullback j) (d.pullback j') f ψ where
  cochain g := m.cochain (j g)
  equivariant _ _ := rfl
  compatible g h := by
    have hm := m.compatible (j g) (j h)
    simp only [pullback_apply, map_mul, hj] at hm ⊢
    exact hm

/-- Cochain data for pointwise products with cocycles that correspond exactly. -/
def pointwiseMulMapData (m : MapData c d f φ) (c₂ : CentralTwoCocycle G A)
    (d₂ : CentralTwoCocycle H B) (h₂ : ∀ g h, d₂ (φ g, φ h) = f (c₂ (g, h))) :
    MapData (c.pointwiseMul c₂) (d.pointwiseMul d₂) f φ where
  cochain := m.cochain
  equivariant _ _ := rfl
  compatible g h := by
    have hm := m.compatible g h
    simp only [pointwiseMul_apply, map_mul, h₂]
    change f (c (g, h)) * f (c₂ (g, h)) * m.cochain (g * h) =
      m.cochain g * m.cochain h * (d (φ g, φ h) * f (c₂ (g, h)))
    change f (c (g, h)) * m.cochain (g * h) = m.cochain g * m.cochain h * d (φ g, φ h) at hm
    calc _ = (f (c (g, h)) * m.cochain (g * h)) * f (c₂ (g, h)) := by ac_rfl
      _ = _ := by rw [hm]; ac_rfl

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GroupExtensionPushout (Section)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u v

section TypeA

variable {r : ℕ} {F : Type u} {F' : Type v} [Field F] [Field F']

theorem specialLinearGroup_coe_map {m : ℕ} (f : F →+* F') (g : SpecialLinearGroup (Fin m) F) :
    ((SpecialLinearGroup.map f g : SpecialLinearGroup (Fin m) F') : Matrix (Fin m) (Fin m) F') =
      f.mapMatrix (g : Matrix (Fin m) (Fin m) F) := rfl

/-- The type `A` Steinberg projection commutes with change of coefficients. -/
theorem typeASteinbergProjection_map (f : F →+* F') (x : TypeASteinbergGroup r F) :
    typeASteinbergProjection r F' (SteinbergGroup.map _ f x) =
      SpecialLinearGroup.map f (typeASteinbergProjection r F x) := by
  have h : (typeASteinbergProjection r F').comp (SteinbergGroup.map _ f) =
      (SpecialLinearGroup.map f).comp (typeASteinbergProjection r F) := by
    apply SteinbergGroup.hom_ext
    intro α t
    simp only [MonoidHom.comp_apply, SteinbergGroup.map_rootGenerator,
      typeASteinbergProjection_rootGenerator, typeARootPoint]
    apply Subtype.ext
    rw [specialLinearGroup_coe_map]
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.one_apply,
      Matrix.single_apply]
    split_ifs <;> simp_all
  exact DFunLike.congr_fun h x

@[simp]
theorem typeASteinbergKernelMap_coe (f : F →+* F') (k : (typeASteinbergProjection r F).ker) :
    (typeASteinbergKernelMap f k : TypeASteinbergGroup r F') = SteinbergGroup.map _ f k := rfl

theorem typeASteinbergKernelMap_defect (f : F →+* F') (α : TypeARoot (r + 1)) (x y : Fˣ) :
    typeASteinbergKernelMap f (typeASteinbergDefect α x y) =
      typeASteinbergDefect α (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom y) :=
  typeASteinbergKernelMap_torusDefect f α x y

/-- Change of coefficients along a ring isomorphism is bijective on `GL_m`. -/
theorem generalLinearMap_bijective {m : ℕ} (e : F ≃+* F') :
    Function.Bijective (Matrix.GeneralLinearGroup.map (n := Fin m) e.toRingHom) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom, fun g => ?_, fun g => ?_⟩
  · ext i j
    simp
  · ext i j
    simp

/-- Centrality of the Steinberg kernel passes back along a ring isomorphism. -/
theorem typeASteinberg_ker_le_center_of_ringEquiv (e : F ≃+* F')
    (hc' : (typeASteinbergProjection r F').ker ≤ Subgroup.center (TypeASteinbergGroup r F')) :
    (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F) := by
  intro k hk
  let E := SteinbergGroup.congr (typeASteinbergData r) e
  have hk' : E k ∈ (typeASteinbergProjection r F').ker := by
    rw [MonoidHom.mem_ker, SteinbergGroup.congr_apply, typeASteinbergProjection_map,
      MonoidHom.mem_ker.mp hk, map_one]
  rw [Subgroup.mem_center_iff]
  intro g
  apply E.injective
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (hc' hk') (E g)

end TypeA

section Cover

variable {r : ℕ} {F : Type u} {F' : Type v} [Field F] [Field F'] {A : Type u} {A' : Type v}
  [CommGroup A] [CommGroup A'] (e : F ≃+* F') (μ : A ≃* A')
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (hc' : (typeASteinbergProjection r F').ker ≤ Subgroup.center (TypeASteinbergGroup r F'))
  (ρ : (typeASteinbergProjection r F).ker →* A) (ρ' : (typeASteinbergProjection r F').ker →* A')
  (hρ : ∀ k, ρ' (typeASteinbergKernelMap e.toRingHom k) = μ (ρ k))

/-- The pushouts of the Steinberg extensions along corresponding kernel characters correspond
over the change of coefficients of the special linear group. -/
def steinbergPushoutMapData :
    NormalizedTwoCocycle.MapData (steinbergPushoutCocycle hc ρ) (steinbergPushoutCocycle hc' ρ')
      μ.toMonoidHom (SpecialLinearGroup.map e.toRingHom) :=
  let s := Section.ofSurjective (typeASteinbergProjection_surjective r F)
  let s' := Section.ofSurjective (typeASteinbergProjection_surjective r F')
  s.centralPushoutMapDataOf ρ hc (steinbergPushoutCocycle hc' ρ') μ.toMonoidHom
    (SpecialLinearGroup.map e.toRingHom)
    ((s'.centralPushoutHom ρ' hc').comp (SteinbergGroup.map _ e.toRingHom))
    (fun w => typeASteinbergProjection_map e.toRingHom w)
    (fun k => by
      have h := s'.centralPushoutHom_kernel ρ' hc' (typeASteinbergKernelMap e.toRingHom k)
      rw [hρ] at h
      exact h)

variable (H : Fˣ →* Fˣ →* A) (H' : F'ˣ →* F'ˣ →* A') (c : ℤ)

/-- The determinant-twisted pullbacks correspond over the change of coefficients of `GL_r`. -/
def kpPullbackMapData
    (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y)) :
    NormalizedTwoCocycle.MapData (kpPullbackCocycle (r := r) (steinbergPushoutCocycle hc ρ) H c)
      (kpPullbackCocycle (r := r) (steinbergPushoutCocycle hc' ρ') H' c)
      μ.toMonoidHom (Matrix.GeneralLinearGroup.map e.toRingHom) :=
  CentralTwoCocycle.pointwiseMulMapData
    (CentralTwoCocycle.pullbackMapData (steinbergPushoutMapData e μ hc hc' ρ ρ' hρ)
      determinantEmbedding determinantEmbedding (Matrix.GeneralLinearGroup.map e.toRingHom)
      (fun g => determinantEmbedding_map e.toRingHom g))
    (determinantTwist H (c + 1)) (determinantTwist H' (c + 1))
    (fun g h => by
      simp only [determinantTwist_apply, Matrix.GeneralLinearGroup.map_det]
      change H' (Units.map e.toMonoidHom _) (Units.map e.toMonoidHom _) ^ (c + 1) =
        μ.toMonoidHom (_ ^ (c + 1))
      rw [hH, map_zpow]
      rfl)

variable (n : ℕ) (hn : (n : F) ≠ 0) (hn' : (n : F') ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (hA' : ∀ a : A', a ^ n = 1)

/-- The Kazhdan–Patterson covers of `GL_r` built from corresponding kernel characters are
isomorphic over the change of coefficients of `GL_r` and of the coefficient group. -/
def steinbergKPCocycleRingEquiv
    (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y)) :
    (steinbergKPCocycle hc ρ n hn hA H c).Extension ≃*
      (steinbergKPCocycle hc' ρ' n hn' hA' H' c).Extension :=
  ((steinbergKPCocycle_equiv hc ρ n hn hA H c).trans
    ((kpPullbackMapData e μ hc hc' ρ ρ' hρ H H' c hH).toMulEquiv μ.bijective
      (generalLinearMap_bijective e))).trans
    (steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c).symm

@[simp]
theorem steinbergKPCocycleRingEquiv_right
    (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y))
    (z : (steinbergKPCocycle hc ρ n hn hA H c).Extension) :
    (steinbergKPCocycleRingEquiv e μ hc hc' ρ ρ' hρ H H' c n hn hn' hA hA' hH z).right =
      Matrix.GeneralLinearGroup.map e.toRingHom z.right := by
  change (steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c
    (steinbergKPCocycleRingEquiv e μ hc hc' ρ ρ' hρ H H' c n hn hn' hA hA' hH z)).right = _
  change (steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c
    ((steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c).symm _)).right = _
  rw [MulEquiv.apply_symm_apply]
  rfl

@[simp]
theorem steinbergKPCocycleRingEquiv_inl
    (hH : ∀ x y, H' (Units.map e.toMonoidHom x) (Units.map e.toMonoidHom y) = μ (H x y))
    (a : A) :
    steinbergKPCocycleRingEquiv e μ hc hc' ρ ρ' hρ H H' c n hn hn' hA hA' hH
        (inl (steinbergKPCocycle hc ρ n hn hA H c) a) =
      inl (steinbergKPCocycle hc' ρ' n hn' hA' H' c) (μ a) := by
  apply (steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c).injective
  change (steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c)
      ((steinbergKPCocycle_equiv hc' ρ' n hn' hA' H' c).symm
        ((kpPullbackMapData e μ hc hc' ρ ρ' hρ H H' c hH).toMonoidHom
          ((steinbergKPCocycleMapData hc ρ n hn hA H c).toMonoidHom
            (inl (steinbergKPCocycle hc ρ n hn hA H c) a)))) =
    (steinbergKPCocycleMapData hc' ρ' n hn' hA' H' c).toMonoidHom
      (inl (steinbergKPCocycle hc' ρ' n hn' hA' H' c) (μ a))
  rw [MulEquiv.apply_symm_apply]
  simp only [NormalizedTwoCocycle.MapData.toMonoidHom_inl, MonoidHom.id_apply]
  rfl

end Cover

end Langlands.KazhdanPatterson
