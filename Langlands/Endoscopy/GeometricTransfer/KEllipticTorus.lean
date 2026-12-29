import Langlands.Endoscopy.GeometricTransfer.KChangedDatum
import Mathlib.Analysis.Complex.Convex
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Ellipticity from the joint fixed cocharacters of a dual torus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Parameter Data
variable {M N : Type} [CommGroup M] [CommGroup N]

namespace Characters

private def orbitProduct (θ : M →* M) : ℕ → (M →* M)
  | 0 => 1
  | n+1 => MonoidHom.id M * (orbitProduct θ n).comp θ

private theorem telescope (θ : M →* M) (n : ℕ) (m : M) :
    θ (orbitProduct θ n m) * m = orbitProduct θ n m * θ^[n] m := by
  induction n generalizing m with
  | zero => change θ 1 * m = 1 * m; rw [map_one]
  | succ n ih =>
    change θ (m * orbitProduct θ n (θ m)) * m = m * orbitProduct θ n (θ m) * θ^[n+1] m
    rw [map_mul, mul_comm (θ m), ih, Function.iterate_succ_apply, mul_comm _ m, mul_assoc]

private theorem eval_product (θ : M →* M) (n : ℕ) (x : ComplexDual M)
    (hx : dualMap θ x = x) (q : ZForm M) : x (q.comp (orbitProduct θ n)) = x q ^ n := by
  induction n with
  | zero =>
    have h : q.comp (orbitProduct θ 0) = 1 := MonoidHom.ext fun _ => map_one q
    rw [h, map_one, pow_zero]
  | succ n ih =>
    have h : q.comp (orbitProduct θ (n+1)) = q * (q.comp (orbitProduct θ n)).comp θ := by
      apply MonoidHom.ext; intro m; exact map_mul q m (orbitProduct θ n (θ m))
    rw [h, map_mul, ← dualMap_apply, hx, ih, pow_succ']

/-- A character trivial on the jointly fixed cocharacters has bounded order
on the joint fixed points. The bound accounts for both actions. -/
theorem fixed_torsion (C : Characters M) (θ : M →* M) (n : ℕ)
    (hp : ∀ m, θ^[n] m = m) (hc : ∀ m, θ (C.τ m) = C.τ (θ m))
    (x : ComplexDual M) (hθ : dualMap θ x = x) (hτ : dualMap C.τ x = x)
    (q : ZForm M) (hq : ∀ m, θ m = m → C.τ m = m → q m = 1) : x q ^ (2 * n) = 1 := by
  have h : (q * q.comp C.τ).comp (orbitProduct θ n) = 1 := by
    apply MonoidHom.ext; intro m
    let y := orbitProduct θ n m
    have hy : θ y = y := mul_right_cancel ((telescope θ n m).trans (by rw [hp]))
    change q y * q (C.τ y) = 1
    rw [← map_mul]
    exact hq _ (by rw [map_mul, hc, hy]) (by rw [map_mul, C.involutive, mul_comm])
  have e := eval_product θ n x hθ (q * q.comp C.τ)
  rw [h, map_one, map_mul, ← dualMap_apply, hτ, ← sq, ← pow_mul] at e
  exact e.symm

end Characters

namespace NormalizingSection
variable {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {E : EndoscopicDatum L a} {C : Characters M} (U : NormalizingSection E C)

/-- Angular points on a twist-fixed cocharacter belong to the connected
centralizer, hence to the dual group of the datum. -/
theorem angular_mem (m : M) (hm : U.θ m = m) (z : ℂˣ) : U.torus (angularPoint m z) ∈ E.dual := by
  let f := fun w => U.torus (angularPoint m (RealWeil.complexPart w))
  have hf : Continuous f := U.continuous _ fun q =>
    (continuous_angularPoint m q).comp RealWeil.continuous_complexPart
  have hg : Continuous fun t => U.torus (angularPoint m t) := hf.comp RealWeil.ofComplex.continuous
  change U.torus (angularPoint m z) ∈ {g | MonoidHom.inl (ComplexGL L.n) RealWeil g ∈ E.group}
  rw [E.dual_eq]
  refine (isPreconnected_range hg).subset_connectedComponentIn ⟨1, by simp⟩ ?_ ⟨z, rfl⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨U.dual _, by rw [U.twist, angularPoint_map, hm]⟩

/-- The ambient torus is the centralizer in the dual group of the angular
points fixed by the twist. The coordinates separate points continuously. -/
structure TorusChart : Prop where
  inj : Function.Injective U.torus
  centralizer : ∀ g ∈ L.dual, (∀ m, U.θ m = m → ∀ z,
    g * U.torus (angularPoint m z) = U.torus (angularPoint m z) * g) → g ∈ Set.range U.torus
  coordinate : ∀ q : ZForm M, ∃ f : ComplexGL L.n → ℂˣ,
    ContinuousOn f (Set.range U.torus) ∧ ∀ x, f (U.torus x) = x q

private theorem fixed_point (H : U.TorusChart) (g : ComplexGL L.n) (hg : g ∈ E.dual)
    (h : ∀ x ∈ E.group, MonoidHom.inl (ComplexGL L.n) RealWeil g * x =
      x * MonoidHom.inl (ComplexGL L.n) RealWeil g) :
    ∃ y, U.torus y = g ∧ dualMap U.θ y = y ∧ dualMap C.τ y = y := by
  have h' := connectedComponentIn_subset _ _ (E.dual_eq ▸
    (show g ∈ {v | MonoidHom.inl (ComplexGL L.n) RealWeil v ∈ E.group} from hg) :
      g ∈ connectedComponentIn {v | v ∈ L.dual ∧ E.s * v = v * E.s} 1)
  obtain ⟨y, rfl⟩ := H.centralizer g h'.1 (fun m hm z => congrArg Prod.fst
    (h (MonoidHom.inl _ RealWeil (U.torus (angularPoint m z))) (U.angular_mem m hm z)))
  refine ⟨y, rfl, H.inj (mul_right_cancel ((U.twist y).symm.trans h'.2)), ?_⟩
  have hj : U.torus y * U.c RealWeil.j = U.c RealWeil.j * U.torus y :=
    congrArg Prod.fst (h _ (U.mem RealWeil.j))
  rw [U.action, C.dualAction_j] at hj
  exact H.inj (mul_right_cancel hj.symm)

private theorem root_constant {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    (f : X → ℂˣ) (hf : ContinuousOn f S) (k : ℕ) (hk : 0 < k) (h : ∀ g ∈ S, f g ^ k = 1)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  let : NeZero k := ⟨hk.ne'⟩
  have ht : (f '' S).Finite := by
    refine (Set.finite_range (fun t : rootsOfUnity k ℂ => t.val)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨f g, (mem_rootsOfUnity _ _).mpr (h g hg)⟩, rfl⟩
  exact ((hS.image f hf).isDiscrete_iff_subsingleton.mp ht.isDiscrete)
    (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)

/-- Ellipticity tested on cocharacters of the full torus. The homomorphism
`p` removes the ambient center on the dual side. -/
theorem elliptic (H : U.TorusChart) (p : M →* N)
    (hz : ∀ x, dualMap p x = 1 → U.torus x ∈ center L.toMatrixLGroup)
    (hp : ∀ m, U.θ m = m → C.τ m = m → p m = 1)
    (hc : ∀ m, U.θ (C.τ m) = C.τ (U.θ m)) (n : ℕ) (hn : 0 < n) (ho : ∀ m, U.θ^[n] m = m) :
    E.IsElliptic := by
  let S := {g | g ∈ E.dual ∧ ∀ x ∈ E.group, MonoidHom.inl (ComplexGL L.n) RealWeil g * x =
    x * MonoidHom.inl (ComplexGL L.n) RealWeil g}
  have h1 : (1 : ComplexGL L.n) ∈ S := ⟨E.dual.one_mem, fun x _ => by rw [map_one, one_mul, mul_one]⟩
  have hS : S ⊆ Set.range U.torus := by
    intro g hg; obtain ⟨y, hy, -⟩ := U.fixed_point H g hg.1 hg.2; exact ⟨y, hy⟩
  intro g hg
  change g ∈ connectedComponentIn S 1 at hg
  obtain ⟨y, rfl⟩ := hS (connectedComponentIn_subset _ _ hg)
  apply hz
  apply MonoidHom.ext
  intro q
  obtain ⟨f, hf, he⟩ := H.coordinate (q.comp p)
  have ht : ∀ v ∈ connectedComponentIn S 1, f v ^ (2*n) = 1 := by
    intro v hv
    have hv' := connectedComponentIn_subset _ _ hv
    obtain ⟨x, rfl, hθ, hτ⟩ := U.fixed_point H v hv'.1 hv'.2
    rw [he]
    exact C.fixed_torsion U.θ n ho hc x hθ hτ _ (fun m hm hm' => by
      rw [MonoidHom.comp_apply, hp m hm hm', map_one])
  have e := root_constant isPreconnected_connectedComponentIn f
    (hf.mono ((connectedComponentIn_subset S 1).trans hS)) (2*n) (by positivity) ht hg
    (mem_connectedComponentIn h1)
  rw [he, ← map_one U.torus, he] at e
  exact e

open SimultaneousTransfer
variable {A B : Type} [CommGroup A] [MulDistribMulAction (GaloisSide ℝ) A]
  [CommGroup B] {D : Coordinates conjugation A B} {P : Presentation D M}

/-- A single elliptic torus suffices for every angular change of the datum. -/
theorem varied_elliptic [Module.Finite ℤ (Additive M)] (V : NormalizingSection E P.source)
    (H : V.TorusChart) (F : P.LiftMap N)
    (hz : ∀ x, dualMap F.a x = 1 → V.torus x ∈ center L.toMatrixLGroup)
    (hp : ∀ m, V.θ m = m → P.source.τ m = m → F.a m = 1)
    (n : ℕ) (hn : 0 < n) (ho : ∀ m, V.θ^[n] m = m)
    (X : P.Difference) (d : D.anti) (t : M) (ha : ∀ l, (X.q l).val = l / V.θ l)
    (ht : P.r t = d.val) : (V.variedDatum X d t ha ht).IsElliptic := by
  let W := V.variedNormalizingSection X d t ha ht
  refine W.elliptic ⟨H.inj, H.centralizer, H.coordinate⟩ F.a hz hp ?_ n hn ho
  intro m
  have h : (X.q (P.source.τ m)).val = P.source.τ (X.q m).val := congrArg Subtype.val (X.equivariant m)
  rw [ha, ha, map_div, div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel h)

end NormalizingSection
end Langlands.Endoscopy.GeometricTransfer.RealPhase
