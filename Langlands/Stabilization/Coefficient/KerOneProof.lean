import Langlands.Stabilization.Coefficient.KerOne
import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Galois.FrobeniusDensity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Finiteness and cyclic vanishing of the dual-centre localization kernel -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open CategoryTheory Galois GaloisCohomology GaloisRepresentation ProfiniteCohomology

section Characters

variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M]

/-- A character of bounded order is determined by roots of unity on finitely many generators. -/
private theorem finite_bounded_characters (k : ℕ) (hk : 0 < k) :
    Finite {z : M →ₗ[ℤ] Additive ℂˣ // k • z = 0} := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨r, x, hx⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  let ev : {z : M →ₗ[ℤ] Additive ℂˣ // k • z = 0} → Fin r → rootsOfUnity k ℂ :=
    fun z i => ⟨(z.val (x i)).toMul, by
      exact congrArg Additive.toMul (LinearMap.congr_fun z.property (x i))⟩
  apply Finite.of_injective ev
  intro z w h
  apply Subtype.ext
  apply LinearMap.ext_on_range hx
  intro i
  exact congrArg (fun u : rootsOfUnity k ℂ => Additive.ofMul u.val) (congrFun h i)

/-- Multiplication by the order of the torsion makes every character divisible by `k`.
The resulting character factors through the free quotient before division. -/
private theorem divide_character (k : ℕ) (hk : 0 < k) (z : M →ₗ[ℤ] Additive ℂˣ) :
    ∃ b : M →ₗ[ℤ] Additive ℂˣ, k • b = Nat.card (Submodule.torsion ℤ M) • z := by
  let T := Submodule.torsion ℤ M
  have : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  let f := Nat.card T • z
  have hf : T ≤ LinearMap.ker f := by
    intro x hx
    have h : Nat.card T • x = 0 := congrArg T.subtype (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : T)))
    change Nat.card T • z x = 0
    rw [← map_nsmul, h, map_zero]
  let p := k • (LinearMap.id : Additive ℂˣ →ₗ[ℤ] Additive ℂˣ)
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (y.toMul : ℂ) hk
    have hne : a ≠ 0 := by
      intro he
      apply y.toMul.ne_zero
      rw [← ha, he, zero_pow hk.ne']
    refine ⟨Additive.ofMul (Units.mk0 a hne), ?_⟩
    exact congrArg Additive.ofMul (Units.ext (show ((Units.mk0 a hne ^ k : ℂˣ) : ℂ) = y.toMul by
      rw [Units.val_pow_eq_pow_val]
      exact ha))
  obtain ⟨b, hb⟩ := Module.projective_lifting_property p (T.liftQ f hf) hp
  exact ⟨b.comp T.mkQ, LinearMap.ext fun x => LinearMap.congr_fun hb (T.mkQ x)⟩

end Characters

section Descent

variable {G A : Type} [Group G] [AddCommGroup A] [Module ℤ A] (σ : Representation ℤ G A)
  (H : Subgroup G) [H.Normal] (hH : H ≤ σ.ker)
  (a : G → A) (ha : ∀ g h, a (g * h) = a g + σ g (a h))
  (hp : ∀ g, ∃ b, a g = σ g b - b)

include hH in
private theorem action_eq_of_coset_eq {s t : G}
    (he : QuotientGroup.mk' H s = QuotientGroup.mk' H t) : σ s = σ t := by
  have h : σ (s⁻¹ * t) = 1 := hH (QuotientGroup.eq.mp he)
  calc
    σ s = σ s * σ (s⁻¹ * t) := by rw [h, mul_one]
    _ = σ t := by rw [← map_mul, mul_inv_cancel_left]

include hH ha hp in
/-- Elementwise coboundaries are zero on the kernel of the action. -/
private theorem cocycle_eq_of_coset_eq {s t : G}
    (he : QuotientGroup.mk' H s = QuotientGroup.mk' H t) : a s = a t := by
  obtain ⟨b, hb⟩ := hp (s⁻¹ * t)
  have h : σ (s⁻¹ * t) = 1 := hH (QuotientGroup.eq.mp he)
  rw [h, Module.End.one_apply, sub_self] at hb
  exact (show a t = a s by
    calc
      a t = a (s * (s⁻¹ * t)) := by rw [mul_inv_cancel_left]
      _ = a s := by rw [ha, hb, map_zero, add_zero]).symm

include hH ha hp in
/-- The value at a lift of a generator determines a cocycle on a finite cyclic quotient. -/
private theorem cyclic_coboundary [Finite (G ⧸ H)] [IsCyclic (G ⧸ H)] :
    ∃ b, ∀ g, a g = σ g b - b := by
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ H)
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨b, hb⟩ := hp s
  refine ⟨b, fun g => ?_⟩
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hq (QuotientGroup.mk' H g))
  have he : QuotientGroup.mk' H g = QuotientGroup.mk' H (s ^ n) := by
    rw [map_pow]
    exact hn.symm
  rw [cocycle_eq_of_coset_eq σ H hH a ha hp he, action_eq_of_coset_eq σ H hH he]
  clear he hn
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := hp 1
    simp only [pow_zero, hc, map_one, Module.End.one_apply, sub_self]
  | succ n ih =>
    rw [pow_succ, ha, ih, hb, map_mul, Module.End.mul_apply, map_sub]
    abel

include hH ha hp in
/-- Sum the descended cocycle and reindex by left translation. -/
private theorem cocycle_sum [Finite (G ⧸ H)] :
    ∃ S : A, ∀ g, Nat.card (G ⧸ H) • a g + σ g S = S := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let π := QuotientGroup.mk' H
  obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective H).hasRightInverse
  refine ⟨∑ q, a (r q), fun g => ?_⟩
  calc
    _ = ∑ q : G ⧸ H, (a g + σ g (a (r q))) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Nat.card_eq_fintype_card, map_sum]
    _ = ∑ q : G ⧸ H, a (r (π g * q)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← ha]
      apply cocycle_eq_of_coset_eq σ H hH a ha hp
      rw [map_mul, hr q, hr (π g * q)]
    _ = _ := Equiv.sum_comp (Equiv.mulLeft (π g)) (fun q => a (r q))

end Descent

section Detection

variable {F : Type} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Local triviality gives a coboundary equation at each conjugate of a geometric Frobenius. -/
private theorem frobenius_coboundary (A : Rep.{0} ℤ Gal(AlgebraicClosure F/F)) [IsSmoothRep A]
    (c : cocycles A 1)
    (hc : cohomologyπ A 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) A 1)
    (v : Global.FinitePlace F) (t : Field.absoluteGaloisGroup F) :
    let g : Γ := t * globalGeometricFrobenius v * t⁻¹
    ∃ b, cochainOf A (cocycleι A 1 c) (fun _ => g) = A.ρ g b - b := by
  let Kv := v.adicCompletion F
  let ι := (PlaceEmbeddings.standard F).finite v
  let s : Γ := t
  let ι' := ι.comp (s⁻¹ : Γ).toAlgHom
  let φ := decompositionHom Kv ι'
  let D := Rep.res φ.toMonoidHom A
  have : IsSmoothRep D := by
    dsimp [D]
    infer_instance
  have hx : (localCohomologyMap Kv ι' A 1).hom (cohomologyπ A 1 c) = 0 :=
    (localCohomologyMap_apply_eq_zero_iff ι ι' A 1 _).mpr (((mem_absoluteSha _ _).mp hc).1 v)
  have hz : cohomologyπ D 1 (cocyclesMap φ (𝟙 D) 1 c) = 0 :=
    (map_cohomologyπ φ (𝟙 D) c).symm.trans hx
  obtain ⟨b, hb⟩ := (cohomologyπ_one_eq_zero_iff D _).mp hz
  let u : Gal(AlgebraicClosure Kv/Kv) := geometricFrobeniusLift v
  have h := hb u
  change cochainOf D (cocycleι D 1 (cocyclesMap φ (𝟙 D) 1 c))
    (fun _ => u) = _ at h
  rw [cochainOf_cocycleι_cocyclesMap] at h
  change cochainOf A (cocycleι A 1 c) (fun _ => φ u) =
    A.ρ (φ u) b - b at h
  have hφ : φ u = t * globalGeometricFrobenius v * t⁻¹ := by
    refine (decompositionHom_comp ι s⁻¹ u).trans ?_
    rw [inv_inv, PlaceEmbeddings.decompositionHom_standard_finite v u]
    rfl
  rw [hφ] at h
  exact ⟨b, h⟩

/-- Intersect the open coset of `g` with the open fibre of a locally constant function. -/
private theorem exists_frobenius_in_fibre {B : Type} (a : Γ → B) (ha : IsLocallyConstant a)
    (H : Subgroup Γ) (ho : IsOpen (H : Set Γ)) (g : Γ) :
    ∃ (v : Global.FinitePlace F) (t : Field.absoluteGaloisGroup F),
      let s : Γ := t * globalGeometricFrobenius v * t⁻¹
      g⁻¹ * s ∈ H ∧ a s = a g := by
  let U := {s : Γ | g⁻¹ * s ∈ H} ∩ {s : Γ | a s = a g}
  have hU : IsOpen U :=
    (ho.preimage (f := fun s : Γ => g⁻¹ * s) (continuous_const.mul continuous_id)).inter
      (ha.isOpen_fiber (a g))
  have hg : g ∈ U := ⟨by change g⁻¹ * g ∈ H; rw [inv_mul_cancel]; exact H.one_mem, rfl⟩
  obtain ⟨s, hs, v, _, _, t, ht⟩ :=
    (dense_conjugates_globalGeometricFrobenius_degreeOne (K := F) ∅).inter_open_nonempty U hU ⟨g, hg⟩
  subst s
  exact ⟨v, t, hs⟩

/-- The local coboundary identity holds at every element, with a possibly varying witness. -/
private theorem pointwise_coboundary (A : Rep.{0} ℤ Gal(AlgebraicClosure F/F)) [IsSmoothRep A]
    (H : Subgroup Γ) [H.Normal] (ho : IsOpen (H : Set Γ))
    (hH : H ≤ A.ρ.ker) (c : cocycles A 1)
    (hc : cohomologyπ A 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) A 1) (g : Γ) :
    ∃ b, cochainOf A (cocycleι A 1 c) (fun _ => g) = A.ρ g b - b := by
  let a (s : Γ) := cochainOf A (cocycleι A 1 c) (fun _ => s)
  have ha : IsLocallyConstant a :=
    (isLocallyConstant_cochainOf (cocycleι A 1 c)).comp_continuous
      (continuous_pi fun _ => continuous_id)
  obtain ⟨v, t, hs, he⟩ := exists_frobenius_in_fibre a ha H ho g
  obtain ⟨b, hb⟩ := frobenius_coboundary A c hc v t
  have hσ : A.ρ g = A.ρ (t * globalGeometricFrobenius v * t⁻¹) :=
    action_eq_of_coset_eq A.ρ H hH (QuotientGroup.eq.mpr hs)
  refine ⟨b, ?_⟩
  rw [hσ]
  exact he.symm.trans hb

end Detection

section Representatives

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} ℤ G) [IsSmoothRep A]

private theorem cocycle_law (c : cocycles A 1) (g h : G) :
    cochainOf A (cocycleι A 1 c) (fun _ => g * h) =
      cochainOf A (cocycleι A 1 c) (fun _ => g) +
        A.ρ g (cochainOf A (cocycleι A 1 c) (fun _ => h)) := by
  apply (cochains_d_one_eq_zero_iff A (cocycleι A 1 c)).mp _ g h
  exact congrArg (fun φ => φ.hom c) ((cochains A).iCycles_d 1 2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsSmoothRep A] in
/-- Add a coboundary so the values are annihilated by `d * |G/H|`. -/
private theorem bounded_representative (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)]
    (hH : H ≤ A.ρ.ker) (d : ℕ)
    (hd : ∀ S : A, ∃ b : A, (d * Nat.card (G ⧸ H)) • b = d • S)
    (a : G → A) (ha : ∀ g h, a (g * h) = a g + A.ρ g (a h))
    (hp : ∀ g, ∃ b, a g = A.ρ g b - b) :
    ∃ (b : A) (f : G ⧸ H → {z : A // (d * Nat.card (G ⧸ H)) • z = 0}),
      ∀ g, (f (QuotientGroup.mk' H g)).val = a g + A.ρ g b - b := by
  obtain ⟨S, hS⟩ := cocycle_sum A.ρ H hH a ha hp
  obtain ⟨b, hb⟩ := hd S
  obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective H).hasRightInverse
  have hbnd (g : G) : (d * Nat.card (G ⧸ H)) • (a g + A.ρ g b - b) = 0 := by
    rw [smul_sub, smul_add, ← map_nsmul, hb, map_nsmul, mul_smul, ← smul_add, hS, sub_self]
  refine ⟨b, fun q => ⟨_, hbnd (r q)⟩, fun g => ?_⟩
  have h := hr (QuotientGroup.mk' H g)
  change a (r (QuotientGroup.mk' H g)) + A.ρ (r (QuotientGroup.mk' H g)) b - b = _
  rw [cocycle_eq_of_coset_eq A.ρ H hH a ha hp h, action_eq_of_coset_eq A.ρ H hH h]

/-- Classes with the same adjusted values at all group elements coincide. -/
private theorem class_eq_of_adjusted_eq (c c' : cocycles A 1) (b b' : A)
    (he : ∀ g, cochainOf A (cocycleι A 1 c) (fun _ => g) + A.ρ g b - b =
      cochainOf A (cocycleι A 1 c') (fun _ => g) + A.ρ g b' - b') :
    (cohomologyπ A 1).hom c = (cohomologyπ A 1).hom c' := by
  rw [← sub_eq_zero, ← map_sub]
  apply (cohomologyπ_one_eq_zero_iff A _).mpr
  refine ⟨b' - b, fun g => ?_⟩
  rw [map_sub, map_sub]
  let a := cochainOf A (cocycleι A 1 c) (fun _ => g)
  let a' := cochainOf A (cocycleι A 1 c') (fun _ => g)
  change a - a' = A.ρ g b' - A.ρ g b - (b' - b)
  have h : a + A.ρ g b - b = a' + A.ρ g b' - b' := he g
  calc
    a - a' = (a + A.ρ g b - b) - a' - A.ρ g b + b := by abel
    _ = _ := by rw [h]; abel

end Representatives

section Kernel

variable {F : Type} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

private theorem finite_kernel (A : Rep.{0} ℤ Gal(AlgebraicClosure F/F)) [IsSmoothRep A]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] (ho : IsOpen (H : Set Γ)) (hH : H ≤ A.ρ.ker)
    (d : ℕ) (hd : ∀ S : A, ∃ b : A, (d * Nat.card (Γ ⧸ H)) • b = d • S)
    (hf : Finite {z : A // (d * Nat.card (Γ ⧸ H)) • z = 0}) :
    Finite (absoluteSha (PlaceEmbeddings.standard F) A 1) := by
  classical
  let X := absoluteSha (PlaceEmbeddings.standard F) A 1
  let B := {z : A // (d * Nat.card (Γ ⧸ H)) • z = 0}
  have h (x : X) : ∃ (c : cocycles A 1) (b : A) (f : Γ ⧸ H → B),
      (cohomologyπ A 1).hom c = x.val ∧ ∀ g, (f (QuotientGroup.mk' H g)).val =
        cochainOf A (cocycleι A 1 c) (fun _ => g) + A.ρ g b - b := by
    obtain ⟨c, hc⟩ := cohomologyπ_surjective A 1 x.val
    have hx : cohomologyπ A 1 c ∈ X := hc.symm ▸ x.property
    obtain ⟨b, f, he⟩ := bounded_representative A H hH d hd
      (fun g => cochainOf A (cocycleι A 1 c) (fun _ => g)) (cocycle_law A c)
      (pointwise_coboundary A H ho hH c hx)
    exact ⟨c, b, f, hc, he⟩
  choose c b f hπ he using h
  apply Finite.of_injective f
  intro x y hxy
  apply Subtype.ext
  rw [← hπ x, ← hπ y]
  apply class_eq_of_adjusted_eq A (c x) (c y) (b x) (b y)
  intro g
  rw [← he x, ← he y, hxy]

private theorem cyclic_kernel (A : Rep.{0} ℤ Gal(AlgebraicClosure F/F)) [IsSmoothRep A]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] [IsCyclic (Γ ⧸ H)]
    (ho : IsOpen (H : Set Γ)) (hH : H ≤ A.ρ.ker) :
    Subsingleton (absoluteSha (PlaceEmbeddings.standard F) A 1) := by
  have hz (x : absoluteSha (PlaceEmbeddings.standard F) A 1) : x.val = 0 := by
    obtain ⟨c, hc⟩ := cohomologyπ_surjective A 1 x.val
    have hx : cohomologyπ A 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) A 1 := hc.symm ▸ x.property
    rw [← hc]
    apply (cohomologyπ_one_eq_zero_iff A c).mpr
    exact cyclic_coboundary A.ρ H hH (fun g => cochainOf A (cocycleι A 1 c) (fun _ => g))
      (cocycle_law A c) (pointwise_coboundary A H ho hH c hx)
  exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩

end Kernel

/-- The localization kernel of a dual centre is finite, and trivial for cyclic action. -/
theorem kerOneFacts : KerOneStatement := by
  intro F M _ _ _ _ ρ hρ
  have : IsSmoothRep (centreRep ρ) := centreRep_smooth ρ hρ
  have : Finite (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) := Subgroup.quotient_finite_of_isOpen _ hρ
  have : Finite (Submodule.torsion ℤ M) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hH : ρ.ker ≤ (centreRep ρ).ρ.ker := by
    intro g hg
    have h : ρ g⁻¹ = 1 := ρ.ker.inv_mem hg
    apply LinearMap.ext
    intro z
    exact congrArg (fun f => (z : M →ₗ[ℤ] Additive ℂˣ).comp f) h
  let d := Nat.card (Submodule.torsion ℤ M)
  let k := d * Nat.card (Gal(AlgebraicClosure F/F) ⧸ ρ.ker)
  have hk : 0 < k := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact ⟨finite_kernel (centreRep ρ) ρ.ker hρ hH d (divide_character (M := M) k hk)
    (finite_bounded_characters (M := M) k hk),
    fun _ => cyclic_kernel (centreRep ρ) ρ.ker hρ hH⟩

end Langlands.Stabilization.Coefficient
