import Langlands.Endoscopy.GeometricTransfer.KJointChange
import Langlands.Endoscopy.GeometricTransfer.KEnclosingWeil

/-! # Relative pairs from two copies of a torus complex -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Principal SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
variable {M N : Type} [CommGroup M] [CommGroup N]

/-- Characters trivial on a distinguished subgroup of a real torus. -/
structure Characters.Kernel (C : Characters M) where
  H : Subgroup M
  stable : ∀ x ∈ H, C.τ x ∈ H

namespace Characters.Kernel
variable {C : Characters M} (K : C.Kernel)

/-- Characters of the quotient of the product by the antidiagonal. -/
def pairs : Subgroup (M × M) where
  carrier := {x | x.1 / x.2 ∈ K.H}
  one_mem' := by change (1 : M) / 1 ∈ K.H; simp
  mul_mem' := by
    intro x y hx hy
    change x.1 * y.1 / (x.2 * y.2) ∈ K.H
    rw [← div_mul_div_comm]
    exact K.H.mul_mem hx hy
  inv_mem' := by
    intro x hx
    change x.1⁻¹ / x.2⁻¹ ∈ K.H
    rw [inv_div_inv, ← inv_div]
    exact K.H.inv_mem hx

def double : Characters K.pairs where
  τ := MonoidHom.mk' (fun x => ⟨(C.τ x.val.1, C.τ x.val.2), by
    change C.τ x.val.1 / C.τ x.val.2 ∈ K.H
    rw [← map_div]
    exact K.stable _ x.property⟩) (fun x y => Subtype.ext (Prod.ext (map_mul C.τ _ _) (map_mul C.τ _ _)))
  involutive x := Subtype.ext (Prod.ext (C.involutive _) (C.involutive _))

def diag : M →* K.pairs :=
  MonoidHom.mk' (fun x => ⟨(x, x), by change x / x ∈ K.H; simp⟩) (fun _ _ => rfl)

def left : K.pairs →* M := (MonoidHom.fst _ _).comp K.pairs.subtype
def right : K.pairs →* M := (MonoidHom.snd _ _).comp K.pairs.subtype

theorem central {z : M →* ℂˣ} (hz : ∀ m ∈ K.H, z m = 1) :
    z.comp K.left = z.comp K.right := by
  apply MonoidHom.ext
  intro m
  have h := hz (m.val.1 / m.val.2) m.property
  rw [map_div, div_eq_one] at h
  exact h

theorem lattice [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)] :
    Module.Free ℤ (Additive K.pairs) ∧ Module.Finite ℤ (Additive K.pairs) := by
  let e : Additive (M × M) ≃+ Additive M × Additive M :=
    { toFun := fun p => (Additive.ofMul p.toMul.1, Additive.ofMul p.toMul.2)
      invFun := fun p => Additive.ofMul (p.1.toMul, p.2.toMul)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact subgroup_lattice K.pairs ⟨Module.Free.of_equiv e.symm.toIntLinearEquiv,
    Module.Finite.equiv e.symm.toIntLinearEquiv⟩
end Characters.Kernel

/-- Restriction to distinguished subgroups is compatible with the differential. -/
structure Arrow.Centres (Q : Arrow M N) where
  source : Q.source.Kernel
  target : Q.target.Kernel
  compat : ∀ n ∈ target.H, Q.p n ∈ source.H

namespace Arrow.Centres
variable {Q : Arrow M N} (D : Q.Centres)

def double : Arrow D.source.pairs D.target.pairs where
  source := D.source.double
  target := D.target.double
  p := MonoidHom.mk' (fun n => ⟨(Q.p n.val.1, Q.p n.val.2), by
    change Q.p n.val.1 / Q.p n.val.2 ∈ D.source.H
    rw [← map_div]
    exact D.compat _ n.property⟩) (fun x y => Subtype.ext (Prod.ext (map_mul Q.p _ _) (map_mul Q.p _ _)))
  equivariant n := Subtype.ext (Prod.ext (Q.equivariant _) (Q.equivariant _))

def first : Q.Square D.double :=
  ⟨D.source.left, D.target.left, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def second : Q.Square D.double :=
  ⟨D.source.right, D.target.right, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Multiplication descends through the antidiagonal. -/
def product : D.double.Square Q :=
  ⟨D.source.diag, D.target.diag, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def relative (x z : X M N) : X D.source.pairs D.target.pairs :=
  D.first.geometric.push x / D.second.geometric.push z

theorem product_relative (x z : X M N) :
    D.product.geometric.push (D.relative x z) = x / z := rfl

/-- The two defect cochains of a possibly nonclosed pair. -/
structure Defects (x : X M N) (c : Γ → Γ → M →* ℂˣ) (b : Γ → N →* ℂˣ) : Prop where
  regular : IsLocallyConstant x.1
  cocycle : ∀ g h, x.1 (g * h) = c g h * (x.1 g * Q.geometric.act₀ g (x.1 h))
  point : ∀ g, Q.geometric.d (x.1 g) = b g * (x.2⁻¹ * Q.geometric.act₁ g x.2)

variable {x z : X M N} {c : Γ → Γ → M →* ℂˣ} {b : Γ → N →* ℂˣ}

theorem cycle (hx : Defects (Q := Q) x c b) (hz : Defects (Q := Q) z c b)
    (hc : ∀ g h m, m ∈ D.source.H → c g h m = 1) (hb : ∀ g n, n ∈ D.target.H → b g n = 1) :
    D.double.geometric.IsCycle (D.relative x z) := by
  let f := D.first.geometric
  let k := D.second.geometric
  refine ⟨(f.regular _ hx.regular).div (k.regular _ hz.regular), fun g h => ?_, fun g => ?_⟩
  · have e : f.f₀ (c g h) = k.f₀ (c g h) := D.source.central (hc g h)
    change f.f₀ (x.1 (g * h)) / k.f₀ (z.1 (g * h)) = f.f₀ (x.1 g) / k.f₀ (z.1 g) *
      D.double.geometric.act₀ g (f.f₀ (x.1 h) / k.f₀ (z.1 h))
    erw [hx.cocycle, hz.cocycle, map_mul, map_mul k.f₀, e, mul_div_mul_left_eq_div,
      map_mul, map_mul, f.eq₀, k.eq₀, map_div (D.double.geometric.act₀ g), div_mul_div_comm]
  · have e : f.f₁ (b g) = k.f₁ (b g) := D.target.central (hb g)
    change D.double.geometric.d (f.f₀ (x.1 g) / k.f₀ (z.1 g)) = (f.f₁ x.2 / k.f₁ z.2)⁻¹ *
      D.double.geometric.act₁ g (f.f₁ x.2 / k.f₁ z.2)
    erw [map_div D.double.geometric.d, ← f.comm, ← k.comm, hx.point, hz.point, map_mul, map_mul k.f₁, e,
      mul_div_mul_left_eq_div, map_mul, map_mul, map_inv f.f₁, map_inv k.f₁, f.eq₁, k.eq₁,
      map_div (D.double.geometric.act₁ g),
      ← div_mul_div_comm, inv_div_inv, inv_div]

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
local instance : Module.Free ℤ (Additive D.source.pairs) := D.source.lattice.1
local instance : Module.Finite ℤ (Additive D.source.pairs) := D.source.lattice.2
local instance : Module.Free ℤ (Additive D.target.pairs) := D.target.lattice.1
local instance : Module.Finite ℤ (Additive D.target.pairs) := D.target.lattice.2

theorem pair {y : Y M N} (h : D.double.geometric.IsCycle (D.relative x z)) (hy : Q.dual.IsCycle y) :
    D.double.pairing.pair (D.relative x z) (D.product.dual.push y) = Q.pairing.pair (x / z) y :=
  D.product.natural _ _ h hy

end Arrow.Centres
end Langlands.Endoscopy.GeometricTransfer.RealPhase
