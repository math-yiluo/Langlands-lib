import Langlands.Stabilization.Coefficient.SL2Centres

/-! # The dual centres for the norm-one torus in `SL₂`: proof

This file proves `Langlands.Stabilization.Coefficient.SL2CentresStatement`. It computes the
centre of the adjoint model of `PGL₂(ℂ)`, the endoscopic dual group, its centre and fixed centre,
ellipticity and the kernel of the outer action for the datum
`Langlands.Endoscopy.Data.SL2EllipticTorus.datum`, and it constructs the global realization
with the zero character module for the ambient centre and the sign representation on `ℤ` for
the torus centre.
-/

noncomputable section

namespace Langlands.Stabilization.Coefficient.SL2Centres

open Endoscopy.Data Endoscopy.Data.SL2EllipticTorus Endoscopy.Generic Endoscopy.Parameter
  Multiplicative

universe u

/-! ### The torus and the Weyl element -/

theorem continuous_entry (i j : Fin 3) : Continuous fun g : ComplexGL 3 => g.val i j :=
  Units.continuous_val.matrix_elem i j

theorem torus_injective : Function.Injective torus := by
  intro s t hst
  have h := congrArg (fun g : ComplexGL 3 => g.val 0 0) hst
  simp only [torus_val, torusMatrix] at h
  exact Units.ext (by simpa using h)

theorem torus_comm (s t : ℂˣ) : torus s * torus t = torus t * torus s := by
  rw [← map_mul, mul_comm, map_mul]

theorem torus_conj (r s : ℂˣ) : torus r * torus s * (torus r)⁻¹ = torus s := by
  rw [torus_comm, mul_inv_cancel_right]

theorem torus_weyl_conj (t s : ℂˣ) :
    torus t * weyl * torus s * (torus t * weyl)⁻¹ = torus s⁻¹ := by
  calc torus t * weyl * torus s * (torus t * weyl)⁻¹
      = torus t * (weyl * torus s * weyl⁻¹) * (torus t)⁻¹ := by group
    _ = torus s⁻¹ := by rw [weyl_conj_torus, torus_conj]

theorem eq_one_or_neg_one_of_inv_eq {t : ℂˣ} (h : t⁻¹ = t) : t = 1 ∨ t = -1 := by
  have h2 : (t : ℂ) * t = 1 := by
    have := congrArg Units.val (mul_inv_cancel t)
    rw [h] at this
    simpa using this
  rcases mul_self_eq_one_iff.1 h2 with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using h1))

/-- The element `2` of `ℂˣ` is not fixed by inversion. -/
theorem two_inv_ne : (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ ≠ Units.mk0 (2 : ℂ) two_ne_zero := by
  intro h
  have := congrArg Units.val h
  norm_num at this

/-- The elements `t(u) n` act on the torus by inversion, which is not an inner automorphism of
the abelian torus. -/
theorem torus_weyl_not_inner (t r : ℂˣ) :
    ∃ s : ℂˣ, torus t * weyl * torus s * (torus t * weyl)⁻¹ ≠ torus r * torus s * (torus r)⁻¹ := by
  refine ⟨Units.mk0 2 two_ne_zero, ?_⟩
  rw [torus_weyl_conj, torus_conj]
  exact fun h => two_inv_ne (torus_injective h)

theorem upper_mul_torus_entry (a : ℂ) (t : ℂˣ) : (upper a * torus t).val 0 1 = -2 * a := by
  simp [upper, upperMatrix, torus_val, torusMatrix, Matrix.mul_apply, Fin.sum_univ_three]

theorem torus_mul_upper_entry (a : ℂ) (t : ℂˣ) : (torus t * upper a).val 0 1 = t * (-2 * a) := by
  simp [upper, upperMatrix, torus_val, torusMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### The centre of the dual group -/

section Dual

variable {W : Type u} [Group W]

theorem eq_one_of_mem_center {g : ComplexGL 3} (hg : g ∈ center (lgroup W)) : g = 1 := by
  obtain ⟨hg, hc⟩ := hg
  have hgD : g ∈ dualGroup := (mem_lgroup_dual g).1 hg
  have hcomm : ∀ x ∈ dualGroup, x * g = g * x := fun x hx =>
    Subgroup.mem_centralizer_iff.1 hc x ((mem_lgroup_dual x).2 hx)
  rcases centralizer_sElt hgD (hcomm sElt (torus_mem _)) with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h := congrArg (fun x : ComplexGL 3 => x.val 0 1) (hcomm (upper 1) (upper_mem 1))
    simp only [upper_mul_torus_entry, torus_mul_upper_entry] at h
    have ht : t = 1 := Units.ext (by rw [Units.val_one]; linear_combination (1 / 2 : ℂ) * h)
    rw [ht, map_one]
  · exfalso
    obtain ⟨s, hs⟩ := torus_weyl_not_inner t 1
    apply hs
    rw [map_one, one_mul, inv_one, mul_one]
    exact mul_inv_eq_of_eq_mul (hcomm (torus s) (torus_mem s)).symm

/-- The adjoint model of `PGL₂(ℂ)` has trivial centre. -/
theorem center_lgroup : center (lgroup W) = ⊥ :=
  eq_bot_iff.2 fun _ hg => Subgroup.mem_bot.2 (eq_one_of_mem_center hg)

end Dual

/-- A subset of `{1, s}` has connected component `{1}` at `1`. -/
theorem eq_one_of_mem_connectedComponentIn {S : Set (ComplexGL 3)} {g : ComplexGL 3}
    (hg : g ∈ connectedComponentIn S 1) (hS : ∀ h ∈ S, h = 1 ∨ h = sElt) : g = 1 := by
  have h1 : (1 : ComplexGL 3) ∈ S := by
    by_contra h1
    rw [connectedComponentIn_eq_empty h1] at hg
    exact Set.notMem_empty g hg
  have hre : Continuous fun g : ComplexGL 3 => (g.val 0 0).re :=
    Complex.continuous_re.comp (continuous_entry 0 0)
  have hsub : connectedComponentIn S 1 ⊆ {g | 0 < (g.val 0 0).re} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hre)
      (isOpen_lt hre (continuous_const (y := (0 : ℝ)))) ?_ ?_ ?_
    · exact Set.disjoint_left.2 fun g (h₁ : 0 < (g.val 0 0).re) (h₂ : (g.val 0 0).re < 0) =>
        lt_asymm h₁ h₂
    · intro g hg
      rcases hS g (connectedComponentIn_subset _ _ hg) with rfl | rfl
      · left
        simp
      · right
        simp [sElt, torus_val, torusMatrix]
    · exact ⟨1, mem_connectedComponentIn h1, by simp⟩
  have hpos := hsub hg
  rcases hS g (connectedComponentIn_subset _ _ hg) with rfl | rfl
  · rfl
  · norm_num [sElt, torus_val, torusMatrix] at hpos

/-! ### The endoscopic datum -/

section Datum

variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (WE : Subgroup W)
  (hWE : WE.index = 2) (hopen : IsOpen (WE : Set W))

omit [TopologicalSpace W] [IsTopologicalGroup W] in
theorem exists_not_mem (hWE : WE.index = 2) : ∃ σ, σ ∉ WE := by
  by_contra hcon
  have htop : WE = ⊤ := eq_top_iff.2 fun σ _ => not_not.1 fun h => hcon ⟨σ, h⟩
  rw [htop, Subgroup.index_top] at hWE
  exact absurd hWE (by norm_num)

theorem weyl_mem_group {σ : W} (hσ : σ ∉ WE) : (weyl, σ) ∈ (datum WE hWE hopen).group := by
  change weyl * (weylHom WE hWE σ)⁻¹ ∈ torusGroup
  rw [weylHom_apply]
  simp only [hσ, ↓reduceIte, mul_inv_cancel]
  exact torusGroup.one_mem

theorem mem_datum_dual {g : ComplexGL 3} : g ∈ (datum WE hWE hopen).dual ↔ g ∈ torusGroup := by
  change g * (weylHom WE hWE 1)⁻¹ ∈ torusGroup ↔ g ∈ torusGroup
  rw [map_one, inv_one, mul_one]

/-- The endoscopic dual group is the torus. -/
theorem datum_dual : (datum WE hWE hopen).dual = torusGroup :=
  Subgroup.ext fun _ => mem_datum_dual WE hWE hopen

theorem mem_datum_centreH {g : ComplexGL 3} :
    g ∈ centreH (datum WE hWE hopen) ↔ g ∈ torusGroup := by
  constructor
  · intro hg
    exact (mem_datum_dual WE hWE hopen).1 (Subgroup.mem_inf.1 hg).1
  · intro hg
    refine Subgroup.mem_inf.2 ⟨(mem_datum_dual WE hWE hopen).2 hg,
      Subgroup.mem_centralizer_iff.2 fun x hx => ?_⟩
    obtain ⟨s, rfl⟩ := (mem_datum_dual WE hWE hopen).1 hx
    obtain ⟨t, rfl⟩ := hg
    exact torus_comm s t

/-- The centre of the endoscopic dual group is the torus. -/
theorem datum_centreH : centreH (datum WE hWE hopen) = torusGroup :=
  Subgroup.ext fun _ => mem_datum_centreH WE hWE hopen

/-- An element of the torus commuting with the whole endoscopic L-group is `1` or `s`. -/
theorem eq_one_or_sElt_of_commute {h : ComplexGL 3} (hd : h ∈ (datum WE hWE hopen).dual)
    (hc : ∀ x ∈ (datum WE hWE hopen).group,
      MonoidHom.inl (ComplexGL (lgroup W).untwisted.n) W h * x =
        x * MonoidHom.inl (ComplexGL (lgroup W).untwisted.n) W h) :
    h = 1 ∨ h = sElt := by
  obtain ⟨t, rfl⟩ := (mem_datum_dual WE hWE hopen).1 hd
  obtain ⟨σ, hσ⟩ := exists_not_mem WE hWE
  have h1 : torus t * weyl = weyl * torus t :=
    congrArg Prod.fst (hc (weyl, σ) (weyl_mem_group WE hWE hopen hσ))
  have h2 : torus t⁻¹ = torus t := by
    rw [← weyl_conj_torus]
    exact mul_inv_eq_of_eq_mul h1.symm
  rcases eq_one_or_neg_one_of_inv_eq (torus_injective h2) with rfl | rfl
  · exact Or.inl (map_one _)
  · exact Or.inr rfl

omit [TopologicalSpace W] [IsTopologicalGroup W] in
/-- The element `(s, 1)` commutes with the endoscopic L-group. -/
theorem sElt_comm (x : ComplexGL 3 × W) (hx : x ∈ endoscopicGroup WE hWE) :
    x * (sElt, (1 : W)) = (sElt, (1 : W)) * x := by
  have h := sElt_conj WE hWE x hx
  simp only [Pi.one_apply, Prod.mk_one_one, one_mul] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- The fixed endoscopic centre is `{1, s}`. -/
theorem mem_datum_fixedH (z : ComplexGL 3) :
    z ∈ fixedH (datum WE hWE hopen) ↔ z = 1 ∨ z = sElt := by
  constructor
  · intro hz
    obtain ⟨hzd, hc⟩ := Subgroup.mem_inf.1 hz
    have hc' := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 hc)
    exact eq_one_or_sElt_of_commute WE hWE hopen hzd fun x hx => (hc' x hx).symm
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · refine Subgroup.mem_inf.2 ⟨(mem_datum_dual WE hWE hopen).2 ⟨-1, rfl⟩,
        Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 fun x hx => ?_)⟩
      exact sElt_comm WE hWE x hx

/-- The datum is elliptic: the fixed centre `{1, s}` has trivial identity component. -/
theorem datum_isElliptic : (datum WE hWE hopen).IsElliptic := by
  unfold EndoscopicDatum.IsElliptic
  intro g hg
  have hg1 : g = 1 := eq_one_of_mem_connectedComponentIn hg fun h hh =>
    eq_one_or_sElt_of_commute WE hWE hopen hh.1 hh.2
  subst hg1
  exact Subgroup.one_mem _

theorem mem_torusGroup_of_mem_outKernel {x : ComplexGL 3}
    (hx : x ∈ (datum WE hWE hopen).outKernel) : x ∈ torusGroup := by
  obtain ⟨⟨hxL, -, z, hz, hxs⟩, k, hk, hconj⟩ := hx
  have hz1 : z = 1 := eq_one_of_mem_center hz
  have hxs' : x * sElt * x⁻¹ = sElt := by
    have h := hxs
    rw [hz1, one_mul] at h
    exact h
  have hcomm : sElt * x = x * sElt := (mul_inv_eq_iff_eq_mul.1 hxs').symm
  have hxD : x ∈ dualGroup := (mem_lgroup_dual x).1 hxL
  obtain ⟨r, rfl⟩ := (mem_datum_dual WE hWE hopen).1 hk
  rcases centralizer_sElt hxD hcomm with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, rfl⟩
  · exfalso
    obtain ⟨s, hs⟩ := torus_weyl_not_inner t r
    exact hs (hconj (torus s) ((mem_datum_dual WE hWE hopen).2 ⟨s, rfl⟩))

/-- The kernel of the outer action is the endoscopic dual group. -/
theorem datum_outKernel : (datum WE hWE hopen).outKernel = (datum WE hWE hopen).dual :=
  le_antisymm (fun _ hx => (mem_datum_dual WE hWE hopen).2
    (mem_torusGroup_of_mem_outKernel WE hWE hopen hx))
    (EndoscopicDatum.dual_le_outKernel _)

end Datum

/-! ### Character coordinates -/

section Coordinates

open scoped Classical

variable {W : Type u} [Group W] (WE : Subgroup W) (hWE : WE.index = 2)

/-- The sign representation of `W` on `ℤ` with kernel `WE`. -/
def signRep : Representation ℤ W ℤ where
  toFun w := if w ∈ WE then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h := Subgroup.mul_mem_iff_of_index_two hWE (a := x) (b := y)
    by_cases hx : x ∈ WE <;> by_cases hy : y ∈ WE <;> simp [hx, hy] at h ⊢ <;> simp [h]

theorem signRep_apply (w : W) : signRep WE hWE w = if w ∈ WE then 1 else -1 := rfl

theorem signRep_ker : (signRep WE hWE).ker = WE := by
  ext σ
  rw [MonoidHom.mem_ker, signRep_apply]
  by_cases hσ : σ ∈ WE
  · simp [hσ]
  · simp only [hσ, ↓reduceIte, iff_false]
    intro h
    have := LinearMap.congr_fun h 1
    norm_num at this

theorem signRep_of_not_mem {σ : W} (hσ : σ ∉ WE) (m : ℤ) : signRep WE hWE σ m = -m := by
  simp [signRep_apply, hσ]

theorem signRep_of_mem {σ : W} (hσ : σ ∈ WE) (m : ℤ) : signRep WE hWE σ m = m := by
  simp [signRep_apply, hσ]

/-- The action of the endoscopic L-group on the torus: conjugation by an element over `σ` is
trivial for `σ ∈ WE` and inversion otherwise. -/
theorem torus_action {g : ComplexGL 3} {σ : W} (hb : g * (weylHom WE hWE σ)⁻¹ ∈ torusGroup)
    {x : ComplexGL 3} (hx : x ∈ torusGroup) : g * x * g⁻¹ = if σ ∈ WE then x else x⁻¹ := by
  obtain ⟨r, hr⟩ := hb
  obtain ⟨t, rfl⟩ := hx
  have hg : g = torus r * weylHom WE hWE σ := mul_inv_eq_iff_eq_mul.1 hr.symm
  subst hg
  rw [weylHom_apply]
  split_ifs
  · rw [mul_one, torus_conj]
  · rw [torus_weyl_conj, map_inv]

end Coordinates

/-- The torus coordinate `ℂˣ ≃* T̂`. -/
def torusEquiv : ℂˣ ≃* torus.range := MonoidHom.ofInjective torus_injective

theorem torus_torusEquiv_symm (g : torus.range) : torus (torusEquiv.symm g) = g.val :=
  (MonoidHom.ofInjective_apply torus_injective).symm.trans
    (congrArg Subtype.val (torusEquiv.apply_symm_apply g))

section Torus

variable {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (WE : Subgroup W)
  (hWE : WE.index = 2) (hopen : IsOpen (WE : Set W))

/-- The torus coordinate of an element of the endoscopic centre. -/
def coord (z : centreH (datum WE hWE hopen)) : ℂˣ :=
  torusEquiv.symm ⟨z.val, (mem_datum_centreH WE hWE hopen).1 z.2⟩

theorem torus_coord (z : centreH (datum WE hWE hopen)) :
    torus (coord WE hWE hopen z) = z.val :=
  torus_torusEquiv_symm _

theorem coord_mk (u : ℂˣ) (h : torus u ∈ centreH (datum WE hWE hopen)) :
    coord WE hWE hopen ⟨torus u, h⟩ = u :=
  torus_injective (torus_coord WE hWE hopen ⟨torus u, h⟩)

theorem coord_mul (z w : centreH (datum WE hWE hopen)) :
    coord WE hWE hopen (z * w) = coord WE hWE hopen z * coord WE hWE hopen w :=
  torus_injective (by
    rw [map_mul, torus_coord, torus_coord, torus_coord]
    rfl)

/-- Evaluation of the characters `m ↦ u ^ m` of `ℤ` at the torus element `t(u)`. -/
def torusEval : centreH (datum WE hWE hopen) ≃* (Multiplicative ℤ →* ℂˣ) where
  toFun z := zpowersMulHom ℂˣ (coord WE hWE hopen z)
  invFun f := ⟨torus ((zpowersMulHom ℂˣ).symm f), (mem_datum_centreH WE hWE hopen).2 ⟨_, rfl⟩⟩
  left_inv z := Subtype.ext (by
    show torus ((zpowersMulHom ℂˣ).symm (zpowersMulHom ℂˣ (coord WE hWE hopen z))) = z.val
    rw [MulEquiv.symm_apply_apply]
    exact torus_coord WE hWE hopen z)
  right_inv f :=
    (congrArg (zpowersMulHom ℂˣ) (coord_mk WE hWE hopen _ _)).trans
      (MulEquiv.apply_symm_apply _ f)
  map_mul' z w := by
    show zpowersMulHom ℂˣ (coord WE hWE hopen (z * w)) = _
    rw [coord_mul, map_mul]

theorem torusEval_apply (z : centreH (datum WE hWE hopen)) (m : ℤ) :
    torusEval WE hWE hopen z (ofAdd m) = coord WE hWE hopen z ^ m :=
  rfl

theorem coord_val (z : centreH (datum WE hWE hopen)) :
    (coord WE hWE hopen z : ℂ) = z.val.val (0 : Fin 3) (0 : Fin 3) := by
  have h : (torus (coord WE hWE hopen z)).val 0 0 = z.val.val (0 : Fin 3) (0 : Fin 3) :=
    congrArg (fun g : ComplexGL 3 => g.val 0 0) (torus_coord WE hWE hopen z)
  rw [← h, torus_val]
  simp [torusMatrix]

theorem coord_inv_val (z : centreH (datum WE hWE hopen)) :
    ((coord WE hWE hopen z)⁻¹ : ℂˣ).val = z.val.val (2 : Fin 3) (2 : Fin 3) := by
  have h : (torus (coord WE hWE hopen z)).val 2 2 = z.val.val (2 : Fin 3) (2 : Fin 3) :=
    congrArg (fun g : ComplexGL 3 => g.val 2 2) (torus_coord WE hWE hopen z)
  rw [← h, torus_val]
  simp [torusMatrix]

theorem continuous_coord : Continuous (coord WE hWE hopen) := by
  rw [Units.continuous_iff]
  constructor
  · have : (Units.val ∘ coord WE hWE hopen) = fun z => z.val.val (0 : Fin 3) (0 : Fin 3) :=
      funext (coord_val WE hWE hopen)
    rw [this]
    exact (continuous_entry 0 0).comp continuous_subtype_val
  · have : (fun z => ((coord WE hWE hopen z)⁻¹ : ℂˣ).val) =
        fun z => z.val.val (2 : Fin 3) (2 : Fin 3) :=
      funext (coord_inv_val WE hWE hopen)
    rw [this]
    exact (continuous_entry 2 2).comp continuous_subtype_val

/-- Evaluation is a topological embedding: evaluation at `1` followed by `t` is a continuous
left inverse. -/
theorem isInducing_torusEval :
    Topology.IsInducing fun z : centreH (datum WE hWE hopen) =>
      fun m : ℤ => torusEval WE hWE hopen z (ofAdd m) := by
  have hφ : (fun z : centreH (datum WE hWE hopen) =>
      fun m : ℤ => torusEval WE hWE hopen z (ofAdd m)) = fun z m => coord WE hWE hopen z ^ m := by
    funext z m
    exact torusEval_apply WE hWE hopen z m
  rw [hφ]
  let ψ : (ℤ → ℂˣ) → centreH (datum WE hWE hopen) := fun f =>
    ⟨torus (f 1), (mem_datum_centreH WE hWE hopen).2 ⟨f 1, rfl⟩⟩
  have hψ : Continuous ψ :=
    Continuous.subtype_mk (continuous_torus.comp (continuous_apply 1)) _
  have hinv : Function.LeftInverse ψ fun z m => coord WE hWE hopen z ^ m := fun z =>
    Subtype.ext (by
      show torus (coord WE hWE hopen z ^ (1 : ℤ)) = z.val
      rw [zpow_one]
      exact torus_coord WE hWE hopen z)
  refine (hinv.isEmbedding hψ ?_).isInducing
  exact continuous_pi fun m => (continuous_coord WE hWE hopen).zpow m

theorem torusEval_action : ∀ b ∈ (datum WE hWE hopen).group, ∀ z : centreH (datum WE hWE hopen),
    ∃ y : centreH (datum WE hWE hopen), y.val = b.1 * z.val * b.1⁻¹ ∧
      ∀ m, torusEval WE hWE hopen y (ofAdd (signRep WE hWE b.2 m)) =
        torusEval WE hWE hopen z (ofAdd m) := by
  intro b hb z
  have h := torus_action WE hWE (g := b.1) (σ := b.2) hb ((mem_datum_centreH WE hWE hopen).1 z.2)
  by_cases hσ : b.2 ∈ WE
  · simp only [hσ, ↓reduceIte] at h
    exact ⟨z, h.symm, fun m => by rw [signRep_of_mem WE hWE hσ]⟩
  · simp only [hσ, ↓reduceIte] at h
    refine ⟨z⁻¹, (Subgroup.coe_inv _ z).trans h.symm, fun m => ?_⟩
    rw [signRep_of_not_mem WE hWE hσ, map_inv, MonoidHom.inv_apply, ofAdd_neg, map_inv, inv_inv]

end Torus

/-! ### The global realization -/

section Global

variable {F : Type} [Field F] [NumberField F] (WE : Subgroup Gal(AlgebraicClosure F/F))
  (hWE : WE.index = 2) (hopen : IsOpen (WE : Set Gal(AlgebraicClosure F/F)))

/-- The trivial character module of the trivial ambient centre. -/
def ambientModel :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F))
      (lgroup Gal(AlgebraicClosure F/F)).untwisted.group
      (center (lgroup Gal(AlgebraicClosure F/F)).untwisted.toMatrixLGroup) where
  M := Unit
  ρ := 1
  smooth := by
    have h : ((1 : Representation ℤ Gal(AlgebraicClosure F/F) Unit).ker :
        Set Gal(AlgebraicClosure F/F)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => MonoidHom.mem_ker.2 rfl
    rw [h]
    exact isOpen_univ
  eval :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun z => Subtype.ext (eq_one_of_mem_center z.2).symm
      right_inv := fun f => MonoidHom.ext fun x => by
        show (1 : Multiplicative Unit →* ℂˣ) x = f x
        rw [MonoidHom.one_apply, Subsingleton.elim x 1, map_one]
      map_mul' := fun _ _ => (mul_one (1 : Multiplicative Unit →* ℂˣ)).symm }
  inducing := by
    have : Subsingleton (center (lgroup Gal(AlgebraicClosure F/F)).untwisted.toMatrixLGroup) :=
      ⟨fun a b => Subtype.ext ((eq_one_of_mem_center a.2).trans (eq_one_of_mem_center b.2).symm)⟩
    exact Topology.IsInducing.of_subsingleton _
  action := fun b _ z => ⟨z, by
    have hz : z.val = 1 := eq_one_of_mem_center z.2
    rw [hz, mul_one, mul_inv_cancel], fun _ => rfl⟩

/-- The character module `ℤ` of the endoscopic centre, with the sign action. -/
def torusModel :
    CentreModel (MonoidHom.id Gal(AlgebraicClosure F/F)) (datum WE hWE hopen).group
      (centreH (datum WE hWE hopen)) where
  M := ℤ
  ρ := signRep WE hWE
  smooth := by
    rw [signRep_ker]
    exact hopen
  eval := torusEval WE hWE hopen
  inducing := isInducing_torusEval WE hWE hopen
  action := torusEval_action WE hWE hopen

/-- The global realization of the two dual centres. -/
def globalData : GlobalData F (datum WE hWE hopen) where
  elliptic := datum_isElliptic WE hWE hopen
  cocycle := isCocycle_one _
  projection := MonoidHom.id _
  continuous := continuous_id
  dense := Function.Surjective.denseRange fun x => ⟨x, rfl⟩
  G := ambientModel
  H := torusModel WE hWE hopen
  pull := LinearEquiv.refl ℤ _
  twist := fun z => ⟨z, by
    change z.val = 1 * z.val * 1⁻¹
    rw [inv_one, one_mul, mul_one], fun _ => rfl⟩
  θ := LinearEquiv.refl ℤ _
  descends := fun _ => rfl
  semisimple := by
    intro d x _
    exact sub_self _

end Global

end SL2Centres

open Endoscopy.Data.SL2EllipticTorus SL2Centres in
/-- Existence of the global realization of the dual centres for the norm-one torus in `SL₂`,
the trivial ambient centre, the fixed endoscopic centre `{1, s}` and the kernel of the outer
action. -/
theorem sl2Centres : SL2CentresStatement := by
  intro F _ _ E h
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hWE : E.fixingSubgroup.index = 2 := E.finrank_eq_fixingSubgroup_index.symm.trans h
  have hopen : IsOpen (E.fixingSubgroup : Set Gal(AlgebraicClosure F/F)) :=
    E.fixingSubgroup_isOpen
  refine ⟨⟨globalData E.fixingSubgroup hWE hopen, ?_⟩, center_lgroup,
    mem_datum_fixedH E.fixingSubgroup hWE hopen, datum_outKernel E.fixingSubgroup hWE hopen⟩
  unfold SL2Coordinates
  refine ⟨rfl, inferInstanceAs (Subsingleton Unit), signRep_ker E.fixingSubgroup hWE,
    LinearEquiv.refl ℤ ℤ, fun z => ?_, fun σ hσ => ?_⟩
  · show ((torusEval E.fixingSubgroup hWE hopen z (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = _
    rw [torusEval_apply, zpow_one]
    exact coord_val E.fixingSubgroup hWE hopen z
  · exact signRep_of_not_mem E.fixingSubgroup hWE hσ 1

end Langlands.Stabilization.Coefficient
