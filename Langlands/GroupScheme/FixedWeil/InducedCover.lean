import Langlands.GroupScheme.FixedWeil.Induction
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Fixed points on an induced cover -/

noncomputable section
set_option autoImplicit false

namespace Langlands.GroupScheme.FixedWeil

open CategoryTheory TensorProduct

universe u v w

variable {R B B' X : Type u} [CommRing R] [CommRing B] [CommRing B'] [Algebra R B]
  [Algebra R B'] [AddCommGroup X] {G : Type v} {H : Type w} [Group G] [Group H]
  (ι : H →* G) (ρ : G →* (B →ₐ[R] B)) (ρ' : H →* (B' →ₐ[R] B'))
  (τ : G →* (X ≃ₗ[ℤ] X)) (π : B →ₐ[R] B')

theorem points_eq_fixedHoms (A : CommAlgCat.{u} (CommRingCat.of R)) :
    points ρ τ A = Induction.fixedHoms τ fun w => Units.map (act ρ A w).toMonoidHom := rfl

/-- The algebra `B` is induced from `B'` along `π`: the values of `π` at the
translates by the elements `s i` identify `B` with a product of copies of `B'`. -/
def IsInducedCover {I : Type*} (s : I → G) : Prop :=
  Function.Bijective fun (b : B) (i : I) => π (ρ (s i)⁻¹ b)

variable {ι ρ ρ' π}

/-- Extension of the test algebra along `π`. -/
abbrev coverUnits (A : CommAlgCat.{u} (CommRingCat.of R)) : (B ⊗[R] A)ˣ →* (B' ⊗[R] A)ˣ :=
  Units.map (Algebra.TensorProduct.map π (AlgHom.id R A)).toMonoidHom

theorem cover_act (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b))
    (A : CommAlgCat.{u} (CommRingCat.of R)) (h : H) (z : B ⊗[R] A) :
    Algebra.TensorProduct.map π (AlgHom.id R A) (act ρ A (ι h) z) =
      act ρ' A h (Algebra.TensorProduct.map π (AlgHom.id R A) z) := by
  unfold act
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp,
    show π.comp (ρ (ι h)) = (ρ' h).comp π from AlgHom.ext (hπ h)]

theorem coverUnits_act (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b))
    (A : CommAlgCat.{u} (CommRingCat.of R)) (h : H) (m : (B ⊗[R] A)ˣ) :
    coverUnits (π := π) A (Units.map (act ρ A (ι h)).toMonoidHom m) =
      Units.map (act ρ' A h).toMonoidHom (coverUnits (π := π) A m) :=
  Units.ext (cover_act hπ A h m)

theorem cover_naturality {A C : CommAlgCat.{u} (CommRingCat.of R)} (f : A ⟶ C)
    (z : B ⊗[R] A) :
    Algebra.TensorProduct.map π (AlgHom.id R C) (((AffineWeil.tensorFunctor R B).map f).hom z) =
      ((AffineWeil.tensorFunctor R B').map f).hom (Algebra.TensorProduct.map π (AlgHom.id R A) z) := by
  let g : A →ₐ[R] C := f.hom
  change Algebra.TensorProduct.map π (AlgHom.id R C) (Algebra.TensorProduct.map (AlgHom.id R B) g z) =
    Algebra.TensorProduct.map (AlgHom.id R B') g (Algebra.TensorProduct.map π (AlgHom.id R A) z)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
  rfl

/-- Restriction of equivariant points along an equivariant map of covers. -/
def restrictCover (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b)) :
    pointFunctor ρ τ ⟶ pointFunctor ρ' (τ.comp ι) where
  app A := GrpCat.ofHom (Induction.restrict (coverUnits_act hπ A))
  naturality A C f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro χ
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    exact cover_naturality f _

theorem restrictCover_app (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b))
    (A : CommAlgCat.{u} (CommRingCat.of R)) (χ : points ρ τ A) (x : Multiplicative X) :
    (((restrictCover τ hπ).app A χ).1 x : B' ⊗[R] A) =
      Algebra.TensorProduct.map π (AlgHom.id R A) (χ.1 x) := rfl

/-- A bijective homomorphism to a product identifies units with the product of
the groups of units. -/
theorem units_pi_bijective {C : Type*} {D : Type*} [Monoid C] [Monoid D] {I : Type*}
    (φ : C →* (I → D)) (hφ : Function.Bijective φ) :
    Function.Bijective fun (u : Cˣ) (i : I) => Units.map ((Pi.evalMonoidHom _ i).comp φ) u := by
  let e := (Units.mapEquiv (MulEquiv.ofBijective φ hφ)).trans MulEquiv.piUnits
  convert e.bijective using 1
  funext u i
  apply Units.ext
  rfl

/-- The induced cover remains induced after any extension of the test algebra. -/
theorem IsInducedCover.tensor {I : Type*} [Finite I] {s : I → G}
    (hb : IsInducedCover ρ π s) (A : CommAlgCat.{u} (CommRingCat.of R)) :
    Function.Bijective fun (m : (B ⊗[R] A)ˣ) (i : I) =>
      coverUnits (π := π) A (Units.map (act ρ A (s i)⁻¹).toMonoidHom m) := by
  classical
  have := Fintype.ofFinite I
  let Φ : B ≃ₐ[R] (I → B') := AlgEquiv.ofBijective
    (AlgHom.pi fun i => π.comp (ρ (s i)⁻¹)) hb
  let e : B ⊗[R] A ≃ₐ[R] (I → B' ⊗[R] A) :=
    ((Algebra.TensorProduct.congr Φ AlgEquiv.refl).trans (Algebra.TensorProduct.comm R _ A)).trans
      ((Algebra.TensorProduct.piRight R R A fun _ => B').trans
        (AlgEquiv.piCongrRight fun _ => Algebra.TensorProduct.comm R A B'))
  have he : (e : B ⊗[R] A →ₐ[R] (I → B' ⊗[R] A)) = AlgHom.pi fun i =>
      (Algebra.TensorProduct.map π (AlgHom.id R A)).comp (act ρ A (s i)⁻¹) :=
    Algebra.TensorProduct.ext' fun b c => rfl
  convert units_pi_bijective e.toRingHom.toMonoidHom e.bijective using 1
  funext m i
  apply Units.ext
  exact (congrFun (congrArg (fun φ : B ⊗[R] A →ₐ[R] (I → B' ⊗[R] A) => φ (m : B ⊗[R] A)) he) i).symm

/-- On an induced cover the restriction of equivariant points is bijective. -/
theorem restrictCover_bijective (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b))
    {I : Type*} [Finite I] {s : I → G} (hs : ∀ g : G, ∃ (i : I) (h : H), g = s i * ι h)
    (hb : IsInducedCover ρ π s) (A : CommAlgCat.{u} (CommRingCat.of R)) :
    Function.Bijective ((restrictCover τ hπ).app A) :=
  Induction.restrict_bijective (fun g g' m => by
      apply Units.ext
      change act ρ A (g * g') m = act ρ A g (act ρ A g' m)
      unfold act
      rw [map_mul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
      rfl)
    (fun m => by
      apply Units.ext
      change act ρ A 1 m = m
      unfold act
      rw [map_one]
      exact congrArg (fun φ : B ⊗[R] A →ₐ[R] B ⊗[R] A => φ m) Algebra.TensorProduct.map_id)
    (coverUnits_act hπ A)
    (Induction.isInduced_of_section (fun g g' m => by
      apply Units.ext
      change act ρ A (g * g') m = act ρ A g (act ρ A g' m)
      unfold act
      rw [map_mul, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
      rfl) (coverUnits_act hπ A) s hs (hb.tensor A))

/-- **Fixed points on an induced cover.** If `B` is induced from `B'` along `π`,
the equivariant points of the fixed Weil restriction along `B` are those along
`B'`, for the restricted actions. -/
def inducedIso (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b))
    {I : Type*} [Finite I] {s : I → G} (hs : ∀ g : G, ∃ (i : I) (h : H), g = s i * ι h)
    (hb : IsInducedCover ρ π s) : pointFunctor ρ τ ≅ pointFunctor ρ' (τ.comp ι) :=
  NatIso.ofComponents
    (fun A => (MulEquiv.ofBijective _ (restrictCover_bijective τ hπ hs hb A)).toGrpIso)
    (fun f => (restrictCover τ hπ).naturality f)

theorem inducedIso_hom (hπ : ∀ (h : H) (b : B), π (ρ (ι h) b) = ρ' h (π b))
    {I : Type*} [Finite I] {s : I → G} (hs : ∀ g : G, ∃ (i : I) (h : H), g = s i * ι h)
    (hb : IsInducedCover ρ π s) : (inducedIso τ hπ hs hb).hom = restrictCover τ hπ := rfl

end Langlands.GroupScheme.FixedWeil
