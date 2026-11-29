import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Langlands.GroupTheory.ProPCharacters

/-!
# Lifting through central extensions when continuous `H²` vanishes

For the trivial representation of a topological group `G` on a topological module `M`, if
Mathlib's continuous cohomology `continuousCohomology 2` vanishes, every continuous inhomogeneous
2-cocycle `G × G → M` is a coboundary, and every homomorphism with open kernel from `G` to the
quotient of a central extension by a discrete `M` lifts to the extension with open kernel
(the cohomological input of Katz 1986, (2.3.5)(3) and (2.3.8.1), p. 96).
-/

open CategoryTheory

namespace TopModuleCat

variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- `Subsingleton` transports along isomorphisms of topological modules. -/
theorem subsingleton_of_iso {A B : TopModuleCat R} (e : A ≅ B) [Subsingleton A] :
    Subsingleton B := by
  constructor
  intro a b
  rw [← Iso.inv_hom_id_apply e a, ← Iso.inv_hom_id_apply e b, Subsingleton.elim (e.inv a) (e.inv b)]

/-- If the homology of a short complex of topological modules is a subsingleton, every cycle is a
boundary. -/
theorem exists_eq_of_subsingleton_homology (S : ShortComplex (TopModuleCat R))
    [Subsingleton S.homology] (x : S.X₂) (hx : S.g x = 0) : ∃ y : S.X₁, S.f y = x := by
  let D : S.LeftHomologyData := ⟨_, _, _, _, _, isLimitKer _, by simp, isColimitCoker _⟩
  have : Subsingleton D.H := subsingleton_of_iso D.homologyIso
  let x' : D.K := ⟨x, hx⟩
  have h0 : D.π x' = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
  refine ⟨y, ?_⟩
  have h1 := congrArg Subtype.val hy
  change _ = x'.1
  rw [← h1]
  rfl

end TopModuleCat

namespace Langlands.Continuous

open TopRep ContRepresentation

universe u

variable {k : Type*} {G M : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup M] [Module k M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul k M]

local notation "X" => TopRep.of (ContRepresentation.trivial k G M)

/-- The map `d X 1`, which gives the homogeneous cochain differential out of degree 0 on
invariant cochains, with trivial coefficients. -/
theorem d_one_apply (f : C(G, M)) (x y : G) :
    (d X 1).hom f x y = f y - f x := by
  rfl

/-- The map `d X 2`, which gives the homogeneous cochain differential out of degree 1 on
invariant cochains, with trivial coefficients. -/
theorem d_two_apply (F : C(G, C(G, M))) (x y z : G) :
    (d X 2).hom F x y z = F y z - F x z + F x y := by
  change F y z - (F x z - F x y) = _
  abel

/-- The map `d X 3`, which gives the homogeneous cochain differential out of degree 2 on
invariant cochains, with trivial coefficients. -/
theorem d_three_apply (T : C(G, C(G, C(G, M)))) (w x y z : G) :
    (d X 3).hom T w x y z = T x y z - T w y z + T w x z - T w x y := by
  change T x y z - (T w y z - (T w x z - T w x y)) = _
  abel

/-- If continuous `H²` with trivial coefficients vanishes, every continuous inhomogeneous
2-cocycle is a coboundary. -/
theorem exists_coboundary_of_subsingleton_two
    [Subsingleton (continuousCohomology 2 X)] (c : C(G × G, M))
    (hc : ∀ g h l : G, c (h, l) - c (g * h, l) + c (g, h * l) - c (g, h) = 0) :
    ∃ f : C(G, M), ∀ g h : G, c (g, h) = f h - f (g * h) + f g := by
  set K := homogeneousCochains X
  let c3 : C((G × G) × G, M) :=
    c.comp ⟨fun v => (v.1.1⁻¹ * v.1.2, v.1.2⁻¹ * v.2), by fun_prop⟩
  let T : C(G, C(G, C(G, M))) := c3.curry.curry
  have hT : ∀ x y z, T x y z = c (x⁻¹ * y, y⁻¹ * z) := fun _ _ _ => rfl
  have hTinv : T ∈ (resolutionX X 3).ρ.invariants := by
    intro g
    ext x y z
    change T (g⁻¹ * x) (g⁻¹ * y) (g⁻¹ * z) = T x y z
    simp only [hT, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  let t : K.X 2 := ⟨T, hTinv⟩
  have ht : (K.d 2 3).hom t = 0 := by
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    ext w x y z
    rw [d_three_apply]
    have := hc (w⁻¹ * x) (x⁻¹ * y) (y⁻¹ * z)
    simp only [mul_assoc, mul_inv_cancel_left] at this
    change T x y z - T w y z + T w x z - T w x y = 0
    simpa only [hT] using this
  have : Subsingleton (K.sc' 1 2 3).homology :=
    TopModuleCat.subsingleton_of_iso (K.homologyIsoSc' 1 2 3 (by simp) (by simp))
  obtain ⟨⟨F, hF⟩, hs⟩ := TopModuleCat.exists_eq_of_subsingleton_homology (K.sc' 1 2 3) t ht
  have hFT : (d X 2).hom F = T := by
    exact (homogeneousCochains.d_apply X 1 ⟨F, hF⟩).symm.trans (congrArg Subtype.val hs)
  refine ⟨F 1, fun g h => ?_⟩
  have e1 := congrArg (fun T' => T' 1 g (g * h)) hFT
  have inv : F g (g * h) = F 1 h := by
    have := congrArg (fun F' => F' g (g * h)) (hF g)
    change F (g⁻¹ * g) (g⁻¹ * (g * h)) = F g (g * h) at this
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using this.symm
  have e2 : F g (g * h) - F 1 (g * h) + F 1 g = c (1⁻¹ * g, g⁻¹ * (g * h)) := by
    rw [← hT, ← d_two_apply]
    exact e1
  rw [inv, inv_one, one_mul, inv_mul_cancel_left] at e2
  exact e2.symm

/-- If continuous `H²(G, M)` vanishes for discrete `M`, every homomorphism with open kernel from
`G` to the quotient `A` of a central extension `E` of `A` by `M` lifts to `E` with open kernel. -/
theorem exists_lift_of_subsingleton_two [DiscreteTopology M]
    [Subsingleton (continuousCohomology 2 X)] {E A : Type*} [Group E] [Group A]
    (β : E →* A) (hβ : Function.Surjective β) (ι : Multiplicative M →* E)
    (hι : Function.Injective ι) (hιβ : ι.range = β.ker) (hcent : ∀ z e, ι z * e = e * ι z)
    (ψ : G →* A) (hψ : IsOpen (ψ.ker : Set G)) :
    ∃ ψ' : G →* E, IsOpen (ψ'.ker : Set G) ∧ ∀ g, β (ψ' g) = ψ g := by
  classical
  let s : A → E := Function.surjInv hβ
  have hs : ∀ a, β (s a) = a := Function.surjInv_eq hβ
  have hmem : ∀ a b : A, s a * s b * (s (a * b))⁻¹ ∈ ι.range := by
    intro a b
    rw [hιβ, MonoidHom.mem_ker]
    simp [hs]
  let κ : A → A → M := fun a b => Multiplicative.toAdd (hmem a b).choose
  have hκ : ∀ a b, s a * s b = ι (Multiplicative.ofAdd (κ a b)) * s (a * b) := by
    intro a b
    simp only [κ, ofAdd_toAdd, (hmem a b).choose_spec, inv_mul_cancel_right]
  have hcoc : ∀ a b c, κ b c - κ (a * b) c + κ a (b * c) - κ a b = 0 := by
    intro a b c
    have h1 : s a * s b * s c = ι (Multiplicative.ofAdd (κ a b + κ (a * b) c)) * s (a * b * c) := by
      rw [hκ a b, mul_assoc, hκ (a * b) c, ← mul_assoc, ofAdd_add, map_mul]
    have h2 : s a * s b * s c = ι (Multiplicative.ofAdd (κ b c + κ a (b * c))) * s (a * b * c) := by
      rw [mul_assoc, hκ b c, ← mul_assoc, ← hcent, mul_assoc, hκ a (b * c), ← mul_assoc,
        ofAdd_add, map_mul, mul_assoc a]
    have h3 := hι (mul_right_cancel (h1.symm.trans h2))
    have h4 : κ a b + κ (a * b) c = κ b c + κ a (b * c) := by
      rw [ofAdd_add, ofAdd_add] at h3
      exact Multiplicative.ofAdd.injective (by rw [ofAdd_add, ofAdd_add]; exact h3)
    rw [sub_eq_zero.mpr (show κ b c - κ (a * b) c + κ a (b * c) = κ a b by
      rw [sub_add_eq_add_sub, ← h4]; abel)]
  let c : C(G × G, M) := ⟨fun x => κ (ψ x.1) (ψ x.2), by
    have hl := ProP.isLocallyConstant_of_isOpen_ker ψ hψ
    exact (IsLocallyConstant.comp₂ (hl.comp_continuous continuous_fst)
      (hl.comp_continuous continuous_snd) κ).continuous⟩
  obtain ⟨f, hf⟩ := exists_coboundary_of_subsingleton_two (k := k) c (fun g h l => by
    simpa [c, map_mul] using hcoc (ψ g) (ψ h) (ψ l))
  have hf' : ∀ g h, κ (ψ g) (ψ h) = f h - f (g * h) + f g := hf
  let ψ' : G →* E := MonoidHom.mk' (fun g => ι (Multiplicative.ofAdd (-f g)) * s (ψ g)) (by
    intro g h
    have e1 : ι (Multiplicative.ofAdd (-f g)) * s (ψ g) * (ι (Multiplicative.ofAdd (-f h)) * s (ψ h))
        = ι (Multiplicative.ofAdd (-f g + -f h + κ (ψ g) (ψ h))) * s (ψ g * ψ h) := by
      rw [ofAdd_add, ofAdd_add, map_mul, map_mul, mul_assoc (ι _ * ι _), ← hκ,
        mul_assoc, ← mul_assoc (s (ψ g)), ← hcent _ (s (ψ g))]
      simp only [mul_assoc]
    rw [e1, hf', ψ.map_mul, show -f g + -f h + (f h - f (g * h) + f g) = -f (g * h) by abel])
  have hψ'_apply : ∀ g, ψ' g = ι (Multiplicative.ofAdd (-f g)) * s (ψ g) := fun _ => rfl
  refine ⟨ψ', ?_, ?_⟩
  · have hfl : IsLocallyConstant f := (IsLocallyConstant.iff_continuous f).mpr f.continuous
    have hl : IsLocallyConstant ψ' :=
      IsLocallyConstant.comp₂ hfl (ProP.isLocallyConstant_of_isOpen_ker ψ hψ)
        (fun m a => ι (Multiplicative.ofAdd (-m)) * s a)
    have : (ψ'.ker : Set G) = ψ' ⁻¹' {1} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [this]
    exact hl.isOpen_fiber 1
  · intro g
    rw [hψ'_apply, map_mul, hs]
    have : ι (Multiplicative.ofAdd (-f g)) ∈ β.ker := hιβ ▸ ⟨_, rfl⟩
    rw [MonoidHom.mem_ker] at this
    rw [this, one_mul]

end Langlands.Continuous
