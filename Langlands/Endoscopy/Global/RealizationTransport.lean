import Langlands.Endoscopy.Global.EllipticData

/-! # Transport of realizations of global endoscopic data along equivalences -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.Endoscopy.Generic.MatrixLGroup

universe u v

variable {W : Type u} [Group W]

/-- The conjugate `(x, 1) H (x, 1)⁻¹` of a subgroup `H` of `GL_n(ℂ) × W`. -/
def conjGroup {n : ℕ} (x : ComplexGL n) (H : Subgroup (ComplexGL n × W)) :
    Subgroup (ComplexGL n × W) :=
  ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • H

theorem mem_conjGroup_iff {n : ℕ} (x : ComplexGL n) (H : Subgroup (ComplexGL n × W))
    (y : ComplexGL n × W) : y ∈ conjGroup x H ↔ (x⁻¹ * y.1 * x, y.2) ∈ H := by
  have e : (ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x))⁻¹ • y =
      (x⁻¹ * y.1 * x, y.2) := by
    rw [← map_inv ConjAct.toConjAct, ConjAct.toConjAct_smul]
    ext <;> simp
  rw [conjGroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, e]

theorem conj_mem_conjGroup {n : ℕ} (x : ComplexGL n) {H : Subgroup (ComplexGL n × W)}
    {g : ComplexGL n} {w : W} (hg : (g, w) ∈ H) : (x * g * x⁻¹, w) ∈ conjGroup x H := by
  rw [mem_conjGroup_iff]
  rw [show x⁻¹ * (x * g * x⁻¹) * x = g by group]
  exact hg

theorem conjGroup_comap {V : Type v} [Group V] {n : ℕ} (x : ComplexGL n)
    (H : Subgroup (ComplexGL n × W)) (f : V →* W) :
    (conjGroup x H).comap (overWeilMap n f) = conjGroup x (H.comap (overWeilMap n f)) := by
  ext y
  rw [Subgroup.mem_comap, mem_conjGroup_iff, mem_conjGroup_iff, Subgroup.mem_comap]
  rfl

theorem preimage_conjGroup {n : ℕ} (x : ComplexGL n) (H : Subgroup (ComplexGL n × W)) :
    (fun g : ComplexGL n => (g, (1 : W))) ⁻¹' (conjGroup x H : Set (ComplexGL n × W)) =
      (fun g => x * g * x⁻¹) ''
        ((fun g : ComplexGL n => (g, (1 : W))) ⁻¹' (H : Set (ComplexGL n × W))) := by
  ext g
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_conjGroup_iff, Set.mem_image]
  constructor
  · intro h
    exact ⟨x⁻¹ * g * x, h, by group⟩
  · rintro ⟨k, hk, rfl⟩
    rw [show x⁻¹ * (x * k * x⁻¹) * x = k by group]
    exact hk

/-- The conjugate of a matrix L-group by `(x, 1)` for `x ∈ GL_n(ℂ)`. -/
abbrev conj (L : MatrixLGroup W) (x : ComplexGL L.n) : MatrixLGroup W where
  n := L.n
  group := conjGroup x L.group
  connected := by
    rw [preimage_conjGroup]
    exact L.connected.image _
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn

theorem mem_dual_conj_iff (L : MatrixLGroup W) (x : ComplexGL L.n) (g : ComplexGL L.n) :
    g ∈ (L.conj x).dual ↔ x⁻¹ * g * x ∈ L.dual :=
  mem_conjGroup_iff x L.group (g, 1)

/-- The dual group of a conjugate stays Zariski closed: if a polynomial `p` vanishes on
`Ĝ`, then `z ↦ p(x⁻¹ z x)` vanishes on `x Ĝ x⁻¹`. -/
theorem algebraic_conj {L : MatrixLGroup W} (hL : L.Algebraic) (x : ComplexGL L.n) :
    (L.conj x).Algebraic := by
  intro y hy
  refine (mem_dual_conj_iff L x y).2 (hL _ fun p hp => ?_)
  have hb : ∀ (f : Fin L.n × Fin L.n → ℂ)
      (h : Fin L.n × Fin L.n → MvPolynomial (Fin L.n × Fin L.n) ℂ)
      (p : MvPolynomial (Fin L.n × Fin L.n) ℂ),
      MvPolynomial.eval f (MvPolynomial.bind₁ h p) =
        MvPolynomial.eval (fun i => MvPolynomial.eval f (h i)) p :=
    fun f h p => MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) f h p
  let q : MvPolynomial (Fin L.n × Fin L.n) ℂ := MvPolynomial.bind₁
    (fun ij : Fin L.n × Fin L.n => ∑ l : Fin L.n, ∑ k : Fin L.n,
      MvPolynomial.C (((x⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) ij.1 k *
        (x : Matrix (Fin L.n) (Fin L.n) ℂ) l ij.2) * MvPolynomial.X (k, l)) p
  have key : ∀ z : ComplexGL L.n, MvPolynomial.eval (fun ij => z.val ij.1 ij.2) q =
      MvPolynomial.eval (fun ij => (x⁻¹ * z * x).val ij.1 ij.2) p := by
    intro z
    rw [hb]
    refine congrArg (fun f => MvPolynomial.eval f p) (funext fun ij => ?_)
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Units.val_mul,
      Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← key]
  exact hy q fun z hz => by
    rw [key]
    exact hp _ ((mem_dual_conj_iff L x z).1 hz)

/-- Conjugation carries normal unipotent subgroups of the dual group of the conjugate to
normal unipotent subgroups of the dual group. -/
theorem reductive_conj {L : MatrixLGroup W}
    (hL : ∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥)
    (x : ComplexGL L.n) :
    ∀ N : Subgroup (L.conj x).dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥ := by
  intro N hN hnil
  let φ : L.dual →* (L.conj x).dual :=
    ((MulAut.conj x).toMonoidHom.comp L.dual.subtype).codRestrict (L.conj x).dual
      (fun g => (mem_dual_conj_iff L x _).2 (by
        show x⁻¹ * (x * g.val * x⁻¹) * x ∈ L.dual
        rw [show x⁻¹ * (x * g.val * x⁻¹) * x = g.val by group]
        exact g.2))
  have hbot : N.comap φ = ⊥ := by
    refine hL _ (hN.comap φ) fun g hg => ?_
    obtain ⟨k, hk⟩ := hnil _ hg
    have e : g.val.val - 1 = ((x⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) *
        ((φ g).val.val - 1) * (x : Matrix (Fin L.n) (Fin L.n) ℂ) := by
      change _ = ((x⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) *
        (((x * g.val * x⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) - 1) *
          (x : Matrix (Fin L.n) (Fin L.n) ℂ)
      simp [mul_sub, sub_mul, mul_assoc]
    refine ⟨k, ?_⟩
    rw [e, Units.conj_pow' x, hk]
    simp
  rw [Subgroup.eq_bot_iff_forall] at hbot ⊢
  intro g hg
  have hφ : φ ⟨x⁻¹ * g.val * x, (mem_dual_conj_iff L x _).1 g.2⟩ = g :=
    Subtype.ext (by
      change x * (x⁻¹ * g.val * x) * x⁻¹ = g.val
      group)
  have h1 := hbot ⟨x⁻¹ * g.val * x, (mem_dual_conj_iff L x _).1 g.2⟩
    (by rw [Subgroup.mem_comap, hφ]; exact hg)
  have h2 : x⁻¹ * g.val * x = 1 := congrArg Subtype.val h1
  apply Subtype.ext
  change g.val = 1
  calc g.val = x * (x⁻¹ * g.val * x) * x⁻¹ := by group
    _ = 1 := by rw [h2]; group

end Langlands.Endoscopy.Generic.MatrixLGroup

namespace Langlands.Stabilization.Elliptic

open MatrixLGroup

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Entries of `A * M(r) * B` are polynomial in `r` when those of `M(r)` are. -/
theorem polynomial_entries_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (M : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i k, ∃ p : Polynomial ℂ, ∀ r, M r i k = p.eval r) (i k : Fin n) :
    ∃ p : Polynomial ℂ, ∀ r, (A * M r * B) i k = p.eval r := by
  choose P hP using h
  refine ⟨∑ m, ∑ l, Polynomial.C (A i l * B m k) * P l m, fun r => ?_⟩
  simp only [Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {a : Choice F G} {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {j : TorusDualPoints a →* ComplexGL L.n} {y : a.lattice (AlgebraicClosure F)}

theorem IsDualRoot.conj (x : ComplexGL L.n) (h : IsDualRoot a L j y) :
    IsDualRoot a (L.conj x) ((MulAut.conj x).toMonoidHom.comp j) y := by
  obtain ⟨hy, u, hinj, hadd, hmem, hpoly, hact⟩ := h
  refine ⟨hy, fun r => x * u r * x⁻¹, fun r s hrs => hinj (by simpa using hrs),
    fun r s => ?_, fun r => (mem_dual_conj_iff L x _).2 ?_, fun i k => ?_, fun z r => ?_⟩
  · simp only [hadd]
    group
  · rw [show x⁻¹ * (x * u r * x⁻¹) * x = u r by group]
    exact hmem r
  · obtain ⟨p, hp⟩ := polynomial_entries_mul (x : Matrix (Fin L.n) (Fin L.n) ℂ)
      ((x⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ) (fun r => (u r).val) hpoly i k
    exact ⟨p, fun r => hp r⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← hact z r]
    group

theorem IsDualRoot.of_conj (x : ComplexGL L.n)
    (h : IsDualRoot a (L.conj x) ((MulAut.conj x).toMonoidHom.comp j) y) :
    IsDualRoot a L j y := by
  obtain ⟨hy, u, hinj, hadd, hmem, hpoly, hact⟩ := h
  refine ⟨hy, fun r => x⁻¹ * u r * x, fun r s hrs => hinj (by simpa using hrs),
    fun r s => ?_, fun r => (mem_dual_conj_iff L x _).1 (hmem r), fun i k => ?_,
    fun z r => ?_⟩
  · simp only [hadd]
    group
  · obtain ⟨p, hp⟩ := polynomial_entries_mul
      ((x⁻¹ : ComplexGL L.n) : Matrix (Fin L.n) (Fin L.n) ℂ)
      (x : Matrix (Fin L.n) (Fin L.n) ℂ) (fun r => (u r).val) hpoly i k
    exact ⟨p, fun r => hp r⟩
  · have h1 := hact z r
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1
    beta_reduce
    rw [← h1]
    group

/-- A dual torus embedding stays one after conjugating both the embedding and the matrix
L-group by `x`. -/
theorem IsDualEmbedding.conj (h : IsDualEmbedding a L j) (x : ComplexGL L.n) :
    IsDualEmbedding a (L.conj x) ((MulAut.conj x).toMonoidHom.comp j) := by
  obtain ⟨hinj, hrange, ⟨p, w, hdiag⟩, hcent, hroot, hgal⟩ := h
  have hrg : ∀ g, g ∈ ((MulAut.conj x).toMonoidHom.comp j).range ↔ x⁻¹ * g * x ∈ j.range := by
    intro g
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, by group⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [hz]; group⟩
  have hcen : ∀ g, g ∈ Subgroup.centralizer
      ((((MulAut.conj x).toMonoidHom.comp j).range : Subgroup (ComplexGL L.n)) :
        Set (ComplexGL L.n)) ↔
      x⁻¹ * g * x ∈ Subgroup.centralizer ((j.range : Subgroup (ComplexGL L.n)) :
        Set (ComplexGL L.n)) := by
    intro g
    simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, hrg]
    constructor
    · intro H k hk
      have h1 := H (x * k * x⁻¹) (by rw [show x⁻¹ * (x * k * x⁻¹) * x = k by group]; exact hk)
      calc k * (x⁻¹ * g * x) = x⁻¹ * ((x * k * x⁻¹) * g) * x := by group
        _ = x⁻¹ * (g * (x * k * x⁻¹)) * x := by rw [h1]
        _ = x⁻¹ * g * x * k := by group
    · intro H k hk
      have h1 := H _ hk
      calc k * g = x * ((x⁻¹ * k * x) * (x⁻¹ * g * x)) * x⁻¹ := by group
        _ = x * ((x⁻¹ * g * x) * (x⁻¹ * k * x)) * x⁻¹ := by rw [h1]
        _ = g * k := by group
  refine ⟨(MulAut.conj x).injective.comp hinj, fun g hg =>
    (mem_dual_conj_iff L x g).2 (hrange ((hrg g).1 hg)), ⟨p * x⁻¹, w, fun z => ?_⟩, ?_, ?_,
    fun σ => ?_⟩
  · have e : p * x⁻¹ * ((MulAut.conj x).toMonoidHom.comp j) z * (p * x⁻¹)⁻¹ =
        p * j z * p⁻¹ := by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    rw [e]
    exact hdiag z
  · ext g
    rw [Subgroup.mem_inf, mem_dual_conj_iff, hcen, hrg, ← Subgroup.mem_inf, hcent]
  · obtain ⟨hred, J, hJ, P, hP, hPred, hcor⟩ := hroot
    refine ⟨hred, J, hJ, P, hP, hPred, ?_⟩
    rw [hcor]
    ext y
    exact ⟨fun hy => hy.conj x, fun hy => hy.of_conj x⟩
  · obtain ⟨g, hg, hgz⟩ := hgal σ
    refine ⟨x * g * x⁻¹, conj_mem_conjGroup x hg, fun z => ?_⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← hgz z]
    group

/-- Conjugation of a dual model by `x ∈ GL_n(ℂ)`: the matrix L-group is replaced by its
conjugate by `(x, 1)` (given as any subgroup `H` equal to it) and every dual torus embedding
is composed with conjugation by `x`. -/
def DualModel.conj (dm : DualModel F G L) (x : ComplexGL L.n)
    {H : Subgroup (ComplexGL L.n × Gal(AlgebraicClosure F/F))}
    (hH : H = conjGroup x L.group)
    (c : _root_.IsConnected ((fun g : ComplexGL L.n => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (H : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))))) :
    DualModel F G ⟨L.n, H, c⟩ where
  closed := by
    subst hH
    have he : ((conjGroup x L.group : Subgroup (ComplexGL L.n × Gal(AlgebraicClosure F/F))) :
        Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) =
        (fun y : ComplexGL L.n × Gal(AlgebraicClosure F/F) => (x⁻¹ * y.1 * x, y.2)) ⁻¹'
          (L.group : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) := by
      ext y
      exact mem_conjGroup_iff x L.group y
    change IsClosed ((conjGroup x L.group : Subgroup _) :
      Set (ComplexGL L.n × Gal(AlgebraicClosure F/F)))
    rw [he]
    exact dm.closed.preimage
      (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd)
  section_exists := by
    subst hH
    obtain ⟨s, hs, hmem⟩ := dm.section_exists
    refine ⟨(MulAut.conj x).toMonoidHom.comp s, ?_, fun σ => ?_⟩
    · show Continuous fun σ => x * s σ * x⁻¹
      exact (continuous_const.mul hs).mul continuous_const
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact conj_mem_conjGroup x (hmem σ)
  algebraic := by
    subst hH
    exact algebraic_conj dm.algebraic x
  reductive := by
    subst hH
    exact reductive_conj dm.reductive x
  embed b := (MulAut.conj x).toMonoidHom.comp (dm.embed b)
  isDual b := by
    subst hH
    exact (dm.isDual b).conj x
  compare b b' e := by
    subst hH
    rw [dm.compare b b' e]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨g, hg, hgz⟩
      refine ⟨x * g * x⁻¹, (mem_dual_conj_iff L x _).2 ?_, fun z => ?_⟩
      · rw [show x⁻¹ * (x * g * x⁻¹) * x = g by group]
        exact hg
      · rw [← hgz z]
        group
    · rintro ⟨g, hg, hgz⟩
      refine ⟨x⁻¹ * g * x, (mem_dual_conj_iff L x _).1 hg, fun z => ?_⟩
      calc x⁻¹ * g * x * dm.embed b' z * (x⁻¹ * g * x)⁻¹ =
          x⁻¹ * (g * (x * dm.embed b' z * x⁻¹) * g⁻¹) * x := by group
        _ = _ := by rw [hgz z]; group

theorem DualModel.conj_embed (dm : DualModel F G L) (x : ComplexGL L.n)
    {H : Subgroup (ComplexGL L.n × Gal(AlgebraicClosure F/F))}
    (hH : H = conjGroup x L.group)
    (c : _root_.IsConnected ((fun g : ComplexGL L.n => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (H : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))))) (b : Choice F G)
    (z : TorusDualPoints b) :
    (dm.conj x hH c).embed b z = x * dm.embed b z * x⁻¹ :=
  rfl

end Langlands.Stabilization.Elliptic

namespace Langlands.Endoscopy.Global

open MatrixLGroup

variable {F : Type} [Field F] [NumberField F] {S : Setting F}

namespace Realization

variable {D E : S.Datum} {x : ComplexGL S.L.n}

theorem conjGroup_eq_of_isEquivalence (h : D.IsEquivalence E x) :
    conjGroup x D.datum.group = E.datum.group :=
  h.2.1

theorem mem_group_iff_of_isEquivalence (h : D.IsEquivalence E x) (y : ComplexGL S.L.n × S.W) :
    y ∈ E.datum.group ↔ (x⁻¹ * y.1 * x, y.2) ∈ D.datum.group := by
  rw [← conjGroup_eq_of_isEquivalence h]
  exact mem_conjGroup_iff x D.datum.group y

theorem mem_dual_iff_of_isEquivalence (h : D.IsEquivalence E x) (g : ComplexGL S.L.n) :
    g ∈ E.datum.dual ↔ x⁻¹ * g * x ∈ D.datum.dual :=
  mem_group_iff_of_isEquivalence h (g, 1)

/-- The realization of an equivalent datum `E` obtained from a realization of `D` by
conjugating its Galois form, its dual model and its local dual models by an equivalence
`x` from `D` to `E`. The realizing group is unchanged. -/
def transport (h : D.IsEquivalence E x) (R : Realization D) : Realization E where
  group := R.group
  quasiSplit := R.quasiSplit
  galoisGroup := conjGroup x R.galoisGroup
  connected := (R.galoisL.conj x).connected
  dual_eq := by
    ext g
    exact (mem_dual_conj_iff R.galoisL x g).trans
      ((SetLike.ext_iff.mp R.dual_eq _).trans (mem_dual_iff_of_isEquivalence h g).symm)
  outer := by
    intro y hy
    have hy' : (x⁻¹ * y.1 * x, y.2) ∈ D.datum.group :=
      (mem_group_iff_of_isEquivalence h y).1 hy
    obtain ⟨g, hg, k, hk, hgk⟩ := R.outer _ hy'
    refine ⟨x * g * x⁻¹, conj_mem_conjGroup x hg, x * k * x⁻¹,
      (mem_dual_iff_of_isEquivalence h _).2 (by
        rw [show x⁻¹ * (x * k * x⁻¹) * x = k by group]
        exact hk), fun u hu => ?_⟩
    have h1 := hgk (x⁻¹ * u * x) ((mem_dual_iff_of_isEquivalence h u).1 hu)
    dsimp only at h1
    calc y.1 * u * y.1⁻¹ = x * ((x⁻¹ * y.1 * x) * (x⁻¹ * u * x) * (x⁻¹ * y.1 * x)⁻¹) * x⁻¹ := by
          group
      _ = x * (g * k * (x⁻¹ * u * x) * (g * k)⁻¹) * x⁻¹ := by rw [h1]
      _ = (x * g * x⁻¹ * (x * k * x⁻¹)) * u * (x * g * x⁻¹ * (x * k * x⁻¹))⁻¹ := by group
  dualModel := R.dualModel.conj x rfl _
  localDualModel v := (R.localDualModel v).conj x (conjGroup_comap x R.galoisGroup _) _

theorem transport_group (h : D.IsEquivalence E x) (R : Realization D) :
    (R.transport h).group = R.group :=
  rfl

/-- Relevance at a place is preserved by transport: an admissible isomorphism for `R` stays
admissible for the transported realization, with the conjugating element `w` of `Ĝ`
replaced by `w x⁻¹`. -/
theorem IsRelevantAt.transport (h : D.IsEquivalence E x) {R : Realization D} {v : Place F}
    (hR : R.IsRelevantAt v) : (R.transport h).IsRelevantAt v := by
  unfold Realization.IsRelevantAt Realization.IsImage at hR ⊢
  obtain ⟨y', j, y, e, t, h1, h2, h3⟩ := hR
  obtain ⟨w, hw, hwe⟩ := e.admissible
  refine ⟨y', j, y, ⟨e.source, e.target, e.iso, w * x⁻¹,
    S.dual.mul_mem hw (S.dual.inv_mem h.1), fun z => ?_⟩, t, h1, h2, h3⟩
  have e1 : ∀ A : ComplexGL S.L.n, w * x⁻¹ * (x * A * x⁻¹) * (w * x⁻¹)⁻¹ = w * A * w⁻¹ :=
    fun A => by group
  rw [← hwe z]
  exact e1 _

theorem IsRelevant.transport (h : D.IsEquivalence E x) {R : Realization D}
    (hR : R.IsRelevant) : (R.transport h).IsRelevant :=
  fun v => IsRelevantAt.transport h (hR v)

end Realization

/-- Transport of realizations along equivalences (Arthur, *A stable trace formula I*, §4):
a realization of `D` gives a realization of any equivalent datum by the same group,
relevant if the given one is. -/
theorem Setting.realizationTransport (S : Setting F) : S.RealizationTransportStatement := by
  intro D E hDE R
  obtain ⟨x, hx⟩ := hDE
  exact ⟨R.transport hx, rfl, fun hR => Realization.IsRelevant.transport hx hR⟩

end Langlands.Endoscopy.Global
