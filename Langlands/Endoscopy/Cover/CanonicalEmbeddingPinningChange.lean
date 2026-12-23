import Langlands.Endoscopy.Cover.CanonicalEmbeddingSigns
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Dual Tits elements under a change of pinning -/

noncomputable section

open scoped Classical

namespace Langlands.Endoscopy.Cover.CanonicalEmbedding

open TransferFactor Multiplicative Langlands.Endoscopy.Parameter

section Transport

variable {W : Type*} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y)

/-- `(g, μ)` carries the pinning `(b, j, x)` to `(b', j', x')`: the simple roots of `b'` are carried
by `μ` onto those of `b`, `j' = Int(g) ∘ j ∘ μ̂` and `x'_a = Int(g) ∘ x_{μ a}` for simple `a`. -/
def IsPinningTransport (b b' : P.Base) (j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x x' : ι → Multiplicative ℂ →* ComplexGL n) (g : ComplexGL n) (μ : P.weylGroup) : Prop :=
  (g, (1 : W)) ∈ grp ∧ (∀ a, a ∈ b'.support ↔ μ.val.indexEquiv a ∈ b.support) ∧
    (∀ t, j' t = g * j (autDual P μ.val t) * g⁻¹) ∧
    ∀ a ∈ b'.support, ∀ c, x' a c = g * x (μ.val.indexEquiv a) c * g⁻¹

theorem conj_mem (g : ComplexGL n) (hg : (g, (1 : W)) ∈ grp) {h : ComplexGL n}
    (hh : (h, (1 : W)) ∈ grp) : (g * h * g⁻¹, (1 : W)) ∈ grp := by
  have e : ((g * h * g⁻¹, (1 : W)) : ComplexGL n × W) = (g, 1) * (h, 1) * (g, 1)⁻¹ := by
    ext <;> simp
  rw [e]
  exact grp.mul_mem (grp.mul_mem hg hh) (grp.inv_mem hg)

/-- A root homomorphism for `y` transported by `Int(g)` is a root homomorphism for `ψ^∨ y`. -/
theorem isDualRootHom_conj (j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n) (g : ComplexGL n)
    (hg : (g, (1 : W)) ∈ grp) (ψ : P.Aut) (hj : ∀ t, j' t = g * j (autDual P ψ t) * g⁻¹)
    (y : Y) (u : Multiplicative ℂ →* ComplexGL n) (hu : IsDualRootHom grp j y u) :
    IsDualRootHom grp j' (ψ.coweightMap y) ((MulAut.conj g).toMonoidHom.comp u) := by
  refine ⟨fun c => conj_mem grp g hg (hu.1 c), fun t c => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hj]
  have h := hu.2 (autDual P ψ t) c
  rw [autDual_apply] at h
  calc g * j (autDual P ψ t) * g⁻¹ * (g * u c * g⁻¹) * (g * j (autDual P ψ t) * g⁻¹)⁻¹
      = g * (j (autDual P ψ t) * u c * (j (autDual P ψ t))⁻¹) * g⁻¹ := by group
    _ = _ := by rw [h]

/-- A simple dual Tits element transported by `Int(g)`. -/
theorem isDualSimpleTitsElement_conj (j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x x' : ι → Multiplicative ℂ →* ComplexGL n) (g : ComplexGL n) (hg : (g, (1 : W)) ∈ grp)
    (ψ : P.Aut) (hj : ∀ t, j' t = g * j (autDual P ψ t) * g⁻¹) (a : ι)
    (hx : ∀ c, x' a c = g * x (ψ.indexEquiv a) c * g⁻¹) {m : ComplexGL n}
    (hm : IsDualSimpleTitsElement grp P j x (ψ.indexEquiv a) m) :
    IsDualSimpleTitsElement grp P j' x' a (g * m * g⁻¹) := by
  obtain ⟨u, hu, hmu, hconj⟩ := hm
  refine ⟨(MulAut.conj g).toMonoidHom.comp u, ?_, ?_, fun t => ?_⟩
  · have h := isDualRootHom_conj grp P j j' g hg ψ hj _ u hu
    rwa [map_neg, RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply] at h
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hx, hmu]
    group
  · rw [hj, hj]
    have hc : autDual P ψ (t.comp (P.coreflection a).toLinearMap.toAddMonoidHom.toMultiplicative) =
        (autDual P ψ t).comp
          (P.coreflection (ψ.indexEquiv a)).toLinearMap.toAddMonoidHom.toMultiplicative := by
      ext y
      change ((t (ofAdd (P.coreflection a (ψ.coweightMap (toAdd y))))) : ℂ) =
        (t (ofAdd (ψ.coweightMap (P.coreflection (ψ.indexEquiv a) (toAdd y)))) : ℂ)
      rw [← RootPairing.Equiv.coweightEquiv_apply, ← RootPairing.Equiv.coweightEquiv_apply,
        RootPairing.Equiv.coweightEquiv_coreflection, Equiv.symm_apply_apply]
    rw [hc, ← hconj]
    group

variable {grp P}

/-- The inverse transport `(g⁻¹, μ⁻¹)` carries `(b', j', x')` back to `(b, j, x)`. -/
theorem IsPinningTransport.symm {b b' : P.Base} {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x x' : ι → Multiplicative ℂ →* ComplexGL n} {g : ComplexGL n} {μ : P.weylGroup}
    (h : IsPinningTransport grp P b b' j j' x x' g μ) :
    IsPinningTransport grp P b' b j' j x' x g⁻¹ μ⁻¹ := by
  obtain ⟨hg, hb, hj, hx⟩ := h
  have hb' : ∀ a, a ∈ b.support ↔ (μ⁻¹).val.indexEquiv a ∈ b'.support := fun a => by
    change a ∈ b.support ↔ μ.val.indexEquiv.symm a ∈ b'.support
    rw [hb, Equiv.apply_symm_apply]
  refine ⟨?_, hb', fun t => ?_, fun a ha c => ?_⟩
  · have e : ((g⁻¹, (1 : W)) : ComplexGL n × W) = (g, 1)⁻¹ := by ext <;> simp
    rw [e]
    exact grp.inv_mem hg
  · rw [hj, ← autDual_mul]
    change j t = g⁻¹ * (g * j (autDual P (μ * μ⁻¹).val t) * g⁻¹) * g⁻¹⁻¹
    rw [mul_inv_cancel, OneMemClass.coe_one, autDual_one]
    group
  · rw [hx _ ((hb' a).mp ha)]
    change x a c = g⁻¹ * (g * x (μ.val.indexEquiv (μ.val.indexEquiv.symm a)) c * g⁻¹) * g⁻¹⁻¹
    rw [Equiv.apply_symm_apply]
    group

theorem ofIdx_indexEquiv (μ : P.weylGroup) (i : ι) :
    RootPairing.weylGroup.ofIdx P (μ.val.indexEquiv i) =
      μ * RootPairing.weylGroup.ofIdx P i * μ⁻¹ :=
  Subtype.ext (LinearAlgebra.RootDatumEllipticDescent.reflection_conj μ.val i).symm

theorem coe_list_eq_map {s : Finset ι} (l : List s) : (l : List ι) = l.map Subtype.val := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a.val) ih

/-- A dual Tits element transported by a change of pinning: `Int(g) n(ω)` is the Tits element of
`μ⁻¹ ω μ` for the transported pinning. -/
theorem isDualTitsElement_conj {b b' : P.Base} {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x x' : ι → Multiplicative ℂ →* ComplexGL n} {g : ComplexGL n} {μ : P.weylGroup}
    (h : IsPinningTransport grp P b b' j j' x x' g μ) {ω : P.weylGroup} {m : ComplexGL n}
    (hm : IsDualTitsElement grp P b j x ω m) :
    IsDualTitsElement grp P b' j' x' (μ⁻¹ * ω * μ) (g * m * g⁻¹) := by
  obtain ⟨hg, hb, hj, hx⟩ := h
  obtain ⟨l, ms, hl, hmin, hf, rfl⟩ := hm
  simp only [coe_list_eq_map, List.map_map, Function.comp_def] at hl hmin hf
  let φ : b.support → b'.support := fun c =>
    ⟨μ.val.indexEquiv.symm c, (hb _).mpr (by rw [Equiv.apply_symm_apply]; exact c.2)⟩
  let φ' : b'.support → b.support := fun a => ⟨μ.val.indexEquiv a, (hb a).mp a.2⟩
  have hφ : ∀ c, RootPairing.weylGroup.ofIdx P (φ c : ι) =
      MulAut.conj μ⁻¹ (RootPairing.weylGroup.ofIdx P (c : ι)) := fun c => by
    rw [MulAut.conj_apply, ← ofIdx_indexEquiv]
    rfl
  have hφ' : ∀ a, RootPairing.weylGroup.ofIdx P (φ' a : ι) =
      MulAut.conj μ (RootPairing.weylGroup.ofIdx P (a : ι)) := fun a => by
    rw [MulAut.conj_apply, ← ofIdx_indexEquiv]
  refine ⟨l.map φ, ms.map (MulAut.conj g), ?_, fun l' hl' => ?_, ?_, ?_⟩
  · simp only [coe_list_eq_map, List.map_map, Function.comp_def, hφ]
    rw [show μ⁻¹ * ω * μ = MulAut.conj μ⁻¹ ω by rw [MulAut.conj_apply, inv_inv], ← hl,
      map_list_prod, List.map_map]
    rfl
  · simp only [coe_list_eq_map, List.map_map, Function.comp_def] at hl'
    have h' : ((l'.map φ').map fun x : b.support => RootPairing.weylGroup.ofIdx P x.val).prod =
        ω := by
      simp only [List.map_map, Function.comp_def, hφ']
      rw [show ω = MulAut.conj μ (μ⁻¹ * ω * μ) by rw [MulAut.conj_apply]; group, ← hl',
        map_list_prod, List.map_map]
      rfl
    have := hmin _ h'
    simpa only [List.length_map] using this
  · rw [coe_list_eq_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    rw [List.forall₂_map_left_iff] at hf
    refine hf.imp fun c m' hc => ?_
    rw [MulAut.conj_apply]
    have hmem : μ.val.indexEquiv.symm c ∈ b'.support :=
      (hb _).mpr (by rw [Equiv.apply_symm_apply]; exact c.2)
    refine isDualSimpleTitsElement_conj grp P j j' x x' g hg μ.val hj _ (hx _ hmem) ?_
    rw [Equiv.apply_symm_apply]
    exact hc
  · rw [← map_list_prod, MulAut.conj_apply]

end Transport

section Torus

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y)

/-- The points of the dual torus separate the points of `Y`: the characters
`y ↦ 2^⟨x, y⟩` already do, by perfectness of the pairing. -/
theorem eq_of_forall_dualPoint (P : RootPairing ι ℤ X Y) {y y' : Y}
    (h : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd y) = t (ofAdd y')) : y = y' := by
  have hx : ∀ x : X, P.toLinearMap x y = P.toLinearMap x y' := fun x => by
    have h1 := h (tensorPoint P.toLinearMap (Units.mk0 2 two_ne_zero) x)
    have h2 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h1
    change ‖((Units.mk0 (2 : ℂ) two_ne_zero ^ P.toLinearMap x y : ℂˣ) : ℂ)‖ =
      ‖((Units.mk0 (2 : ℂ) two_ne_zero ^ P.toLinearMap x y' : ℂˣ) : ℂ)‖ at h2
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_two] at h2
    exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2
  exact (LinearMap.IsPerfPair.bijective_right P.toLinearMap).1 (LinearMap.ext hx)

variable {P}

/-- An automorphism of the pairing is determined by its action on the dual torus. -/
theorem autDual_injective {ψ ψ' : P.Aut} (h : ∀ t, autDual P ψ t = autDual P ψ' t) : ψ = ψ' := by
  apply RootPairing.Equiv.coweightHom_injective P
  apply MulOpposite.unop_injective
  rw [RootPairing.Equiv.coweightHom_op, RootPairing.Equiv.coweightHom_op]
  ext y
  exact eq_of_forall_dualPoint P fun t => DFunLike.congr_fun (h t) (ofAdd y)

theorem forall₂_simpleTits_conj {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : ι → Multiplicative ℂ →* ComplexGL n} {L : List ι} {ms : List (ComplexGL n)}
    (h : List.Forall₂ (fun i m' => IsDualSimpleTitsElement grp P j x i m') L ms)
    (t : Multiplicative Y →* ℂˣ) :
    ms.prod * j t * ms.prod⁻¹ =
      j (autDual P (L.map fun i => RootPairing.weylGroup.ofIdx P i).prod.val t) := by
  induction h generalizing t with
  | nil =>
    simp only [List.prod_nil, List.map_nil, one_mul, inv_one, mul_one, OneMemClass.coe_one]
    rfl
  | @cons i m' L ms hi _ ih =>
    obtain ⟨_, _, _, hconj⟩ := hi
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      show m' * ms.prod * j t * (m' * ms.prod)⁻¹ = m' * (ms.prod * j t * ms.prod⁻¹) * m'⁻¹ by
        group, ih, hconj]
    rfl

/-- A dual Tits element of `ω` acts on the torus as `ω`. -/
theorem isDualTitsElement_conj_torus {b : P.Base} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : ι → Multiplicative ℂ →* ComplexGL n} {ω : P.weylGroup} {m : ComplexGL n}
    (hm : IsDualTitsElement grp P b j x ω m) (t : Multiplicative Y →* ℂˣ) :
    m * j t * m⁻¹ = j (autDual P ω.val t) := by
  obtain ⟨l, ms, hl, -, hf, rfl⟩ := hm
  rw [← hl]
  exact forall₂_simpleTits_conj hf t

/-- If `s` acts on the torus as the automorphism `τ` and permutes the simple root homomorphisms of
a dual splitting, then it carries the simple root `i` to `τ i`. -/
theorem section_conj_root {b : P.Base} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : ι → Multiplicative ℂ →* ComplexGL n} {s₀ : W → ComplexGL n}
    (hsplit : IsDualSplitting grp P b j x s₀) (w : W) (τ : P.Aut)
    (hs : ∀ t, s₀ w * j t * (s₀ w)⁻¹ = j (autDual P τ t)) (i : ι) (hi : i ∈ b.support) :
    τ.indexEquiv i ∈ b.support ∧ ∀ c, s₀ w * x i c * (s₀ w)⁻¹ = x (τ.indexEquiv i) c := by
  obtain ⟨i', hi', hx⟩ := hsplit.section_root w i hi
  have hinv : ∀ t, j t = s₀ w * j (autDual P τ⁻¹ t) * (s₀ w)⁻¹ := fun t => by
    rw [hs, ← autDual_mul, mul_inv_cancel, autDual_one]
  have heq : P.coroot (τ.indexEquiv i) = P.coroot i' := by
    refine eq_of_forall_dualPoint P fun t => Units.ext ?_
    have h1 := (hsplit.root_hom i' hi').2 t (ofAdd 1)
    rw [← hx, hinv t,
      show s₀ w * j (autDual P τ⁻¹ t) * (s₀ w)⁻¹ * (s₀ w * x i (ofAdd 1) * (s₀ w)⁻¹) *
          (s₀ w * j (autDual P τ⁻¹ t) * (s₀ w)⁻¹)⁻¹ =
        s₀ w * (j (autDual P τ⁻¹ t) * x i (ofAdd 1) * (j (autDual P τ⁻¹ t))⁻¹) * (s₀ w)⁻¹ by
          group,
      (hsplit.root_hom i hi).2, hx] at h1
    have h2 := hsplit.root_injective i' hi' h1
    simp only [toAdd_ofAdd, mul_one, EmbeddingLike.apply_eq_iff_eq] at h2
    rw [autDual_apply, RootPairing.Hom.coroot_coweightMap_apply] at h2
    exact h2
  have hii : τ.indexEquiv i = i' := P.coroot.injective heq
  rw [hii]
  exact ⟨hi', hx⟩

end Torus

section Conjugacy

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y) [Fintype ι]

theorem mul_comm_aux {A : Type*} [CommGroup A] {a b c d e : A} (h : a * b * c = d * e)
    (hc : c * c = 1) (he : e * e = 1) : a * e * b = c * d :=
  calc a * e * b = a * b * (c * c) * e := by rw [hc, mul_one, mul_right_comm]
    _ = a * b * c * c * e := by rw [← mul_assoc (a * b) c c]
    _ = d * e * c * e := by rw [h]
    _ = c * d * (e * e) := by simp only [mul_comm, mul_left_comm]
    _ = c * d := by rw [he, mul_one]

theorem mul_comm_aux' {A : Type*} [CommGroup A] {z c t s u t₁ : A} (h : c * t * s = u * t₁) :
    z * c * t * s = u * z * t₁ :=
  calc z * c * t * s = z * (c * t * s) := by simp only [mul_assoc]
    _ = z * (u * t₁) := by rw [h]
    _ = u * z * t₁ := by rw [mul_left_comm, ← mul_assoc]

/-- `∏ α(-1)` over the roots `α` positive for `pos` with `μα` negative. -/
def negSigns (pos : ι → Prop) (μ : P.Aut) : Multiplicative Y →* ℂˣ :=
  signProd P (fun k => pos k ∧ ¬ pos (μ.indexEquiv k))

/-- The product `∏ α(-1)` of the gauge change from `p` to `q` at `σ`: over the `α` with
`p(α), ¬p(σ⁻¹α), q(α), q(σ⁻¹α)` or with `p(α), p(σ⁻¹α), ¬q(α), q(σ⁻¹α)`. -/
def gaugeSigns (p q : ι → Prop) (σ : P.Aut) : Multiplicative Y →* ℂˣ :=
  signProd P (fun k =>
    (p k ∧ ¬ p (σ⁻¹.indexEquiv k) ∧ q k ∧ q (σ⁻¹.indexEquiv k)) ∨
    (p k ∧ p (σ⁻¹.indexEquiv k) ∧ ¬ q k ∧ q (σ⁻¹.indexEquiv k)))

/-- The conjugacy behind the change of pinning, in an abstract group `G` containing the dual
torus through `j`. Let `n(μ), n(ω), n(ν), n(v), n(μω)` be elements acting on `j` as `μ, ω`, with
the Tits product laws `n(μ) n(ω) = t(μ,ω) n(μω)` and `n(ν) n(v) = t(ν,v) n(μω)` (note
`νv = μω`), and let `s` act on `j` as `τ = ω⁻¹σ` with `s n(μ) s⁻¹ = n(v)`. Then
`h = n(μ) j(u)` conjugates `j(z) n(ω) s` into `j(μ̂(z c)) n(ν) s`, where `c` is the gauge change
from `pos` to `pos ∘ μ` at `σ` and `u` the product over the roots made negative by `μ`. -/
theorem conj_eq_of_titsSigns (pos : ι → Prop) (hpos : ∀ k, pos (negIdx P k) ↔ ¬ pos k)
    (μ ω σ ν v : P.Aut) (hτ : ∀ k, pos ((ω⁻¹ * σ).indexEquiv k) ↔ pos k)
    (hν : ν = μ * σ * μ⁻¹ * (ω⁻¹ * σ)⁻¹) (hv : v = (ω⁻¹ * σ) * μ * (ω⁻¹ * σ)⁻¹)
    {G : Type*} [Group G] (j : (Multiplicative Y →* ℂˣ) →* G) (nμ nω nν nv nμω s : G)
    (hμ : ∀ t, nμ * j t * nμ⁻¹ = j (autDual P μ t))
    (hω : ∀ t, nω * j t * nω⁻¹ = j (autDual P ω t))
    (hs : ∀ t, s * j t * s⁻¹ = j (autDual P (ω⁻¹ * σ) t))
    (hsn : s * nμ * s⁻¹ = nv)
    (h1 : nμ * nω = j (titsSigns P pos μ ω) * nμω)
    (h2 : nν * nv = j (titsSigns P pos ν v) * nμω) (z : Multiplicative Y →* ℂˣ) :
    j (autDual P μ (z * gaugeSigns P pos (fun k => pos (μ.indexEquiv k)) σ)) * nν * s =
      (nμ * j (negSigns P pos μ)) * (j z * nω * s) * (nμ * j (negSigns P pos μ))⁻¹ := by
  have E := autDual_gauge_mul_eq_titsSigns P pos hpos μ ω σ ν v hτ hν hv
  set u := negSigns P pos μ with hu_def
  set c := gaugeSigns P pos (fun k => pos (μ.indexEquiv k)) σ with hc_def
  set t1 := titsSigns P pos μ ω with ht1
  set t2 := titsSigns P pos ν v with ht2
  change autDual P μ c * autDual P μ (autDual P σ u) * autDual P μ u = t1 * t2 at E
  have hμ' : ∀ t, nμ * j t = j (autDual P μ t) * nμ := fun t => by rw [← hμ t]; group
  have hω' : ∀ t, nω * j t = j (autDual P ω t) * nω := fun t => by rw [← hω t]; group
  have hs' : ∀ t, s * j t = j (autDual P (ω⁻¹ * σ) t) * s := fun t => by rw [← hs t]; group
  have hsn' : s * nμ = nv * s := by rw [← hsn]; group
  have hjc : ∀ a b, j a * j b = j b * j a := fun a b => by
    rw [← map_mul, mul_comm a b, map_mul]
  have hμω : ∀ t, nμω * j t = j (autDual P μ (autDual P ω t)) * nμω := fun t => by
    have e : nμω = (j t1)⁻¹ * (nμ * nω) := by rw [h1]; group
    rw [e]
    calc (j t1)⁻¹ * (nμ * nω) * j t = (j t1)⁻¹ * (nμ * (nω * j t)) := by group
      _ = (j t1)⁻¹ * ((nμ * j (autDual P ω t)) * nω) := by rw [hω']; group
      _ = (j t1)⁻¹ * (j (autDual P μ (autDual P ω t)) * nμ * nω) := by rw [hμ']
      _ = ((j t1)⁻¹ * j (autDual P μ (autDual P ω t))) * (nμ * nω) := by group
      _ = (j (autDual P μ (autDual P ω t)) * (j t1)⁻¹) * (nμ * nω) := by
        rw [← map_inv, hjc]
      _ = j (autDual P μ (autDual P ω t)) * ((j t1)⁻¹ * (nμ * nω)) := by group
  have hu2 : autDual P μ u * autDual P μ u = 1 := by
    rw [← map_mul, hu_def, negSigns, signProd_mul_self, map_one]
  have ht2sq : t2 * t2 = 1 := by rw [ht2, titsSigns, signProd_mul_self]
  have E' := mul_comm_aux (A := Multiplicative Y →* ℂˣ) E hu2 ht2sq
  have key : autDual P μ (z * c) * t2 * autDual P μ (autDual P ω (autDual P (ω⁻¹ * σ) u)) =
      autDual P μ (u * z) * t1 := by
    rw [← autDual_mul P ω, mul_inv_cancel_left, map_mul, map_mul]
    exact mul_comm_aux' (A := Multiplicative Y →* ℂˣ) E'
  rw [eq_mul_inv_iff_mul_eq]
  calc j (autDual P μ (z * c)) * nν * s * (nμ * j u)
      = j (autDual P μ (z * c)) * nν * (s * nμ) * j u := by group
    _ = j (autDual P μ (z * c)) * (nν * nv) * (s * j u) := by rw [hsn']; group
    _ = j (autDual P μ (z * c)) * j t2 * (nμω * j (autDual P (ω⁻¹ * σ) u)) * s := by
        rw [h2, hs']; group
    _ = j (autDual P μ (z * c)) * j t2 *
          j (autDual P μ (autDual P ω (autDual P (ω⁻¹ * σ) u))) * nμω * s := by
        rw [hμω]; group
    _ = j (autDual P μ (z * c) * t2 *
          autDual P μ (autDual P ω (autDual P (ω⁻¹ * σ) u))) * nμω * s := by
        rw [map_mul j, map_mul j]
    _ = j (autDual P μ (u * z) * t1) * nμω * s := by rw [key]
    _ = j (autDual P μ (u * z)) * (j t1 * nμω) * s := by rw [map_mul j]; group
    _ = j (autDual P μ (u * z)) * (nμ * nω) * s := by rw [h1]
    _ = nμ * j (u * z) * nω * s := by rw [hμ']; group
    _ = nμ * j u * (j z * nω * s) := by rw [map_mul j]; group

end Conjugacy

end Langlands.Endoscopy.Cover.CanonicalEmbedding
