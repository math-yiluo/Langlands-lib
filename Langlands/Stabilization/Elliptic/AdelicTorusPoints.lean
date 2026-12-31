import Langlands.Stabilization.TwistedElliptic.CocharacterCoordinates
import Langlands.Stabilization.Elliptic.AdelicTorusTensor

/-! # Local projections and interpolation for split torus points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.AdelicLocalization

open Global GroupScheme GroupScheme.TorusPointsTensorGalois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Evaluation

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

abbrev Lat := cocharacterLattice (baseChanged F E T)

abbrev action : Representation Z.{u} Gal(E/F) (Lat F E T) := (latticeRepresentation F E T).ρ

/-- An explicit splitting trivializes the underlying lattice. -/
theorem coords (hs : IsSplitTorus (baseChanged F E T).toGrp) :
    ∃ I : Type u, Finite I ∧ Nonempty (Lat F E T ≃ₗ[Z.{u}] (I → Z.{u})) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hs
  exact ⟨I, hI, ⟨(TorusPointsTensor.latticeCongr
    (T := baseChanged F E T) (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of E)) I)
    e).trans (TorusPointsTensor.latticeCoordinates E I)⟩⟩

variable {A B : Type u} [CommRing A] [CommRing B]
  [Algebra F A] [Algebra F B] [Algebra E A] [Algebra E B]
  [IsScalarTower F E A] [IsScalarTower F E B]

private theorem tensor_eval {C C' D X Y : Type u} [CommGroup C] [CommGroup C'] [AddCommGroup D]
    [CommGroup X] [CommGroup Y]
    (l : Additive C ⊗[Z.{u}] D ≃ₗ[Z.{u}] Additive X) (r : Additive C' ⊗[Z.{u}] D ≃ₗ[Z.{u}] Additive Y)
    (a : Additive C →ₗ[Z.{u}] Additive C') (b : D →ₗ[Z.{u}] D) (h : X →* Y)
    (c : C → D → X) (d : C' → D → Y)
    (hl : ∀ u v, l (Additive.ofMul u ⊗ₜ[Z.{u}] v) = Additive.ofMul (c u v))
    (hr : ∀ u v, r (Additive.ofMul u ⊗ₜ[Z.{u}] v) = Additive.ofMul (d u v))
    (a' : C → C') (b' : D → D)
    (ha : ∀ u, a (Additive.ofMul u) = Additive.ofMul (a' u)) (hb : ∀ v, b v = b' v)
    (he : ∀ u v, h (c u v) = d (a' u) (b' v))
    (x : Additive C ⊗[Z.{u}] D) :
    r (TensorProduct.map a b x) = Additive.ofMul (h (l x).toMul) := by
  induction x with
  | tmul u v =>
    obtain ⟨w, rfl⟩ := Additive.ofMul.surjective u
    rw [TensorProduct.map_tmul, ha, hb, hr, hl, toMul_ofMul, he]
  | add _ _ hx hy =>
    rw [map_add, map_add, hx, hy, map_add, toMul_add, map_mul, ofMul_mul]

private def value (u : Aˣ) (ν : Lat F E T) :=
  WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) A u

private theorem value_map (σ : Gal(E/F)) (f : A →ₐ[F] B)
    (hf : ∀ x, f (algebraMap E A x) = algebraMap E B (σ x)) (u : Aˣ) (ν ν' : Lat F E T)
    (hν : cocharacterLattice.galoisRepresentation F E T σ ν = ν') :
    Lie.affineMap T.toGrp f (value F E T u ν) = value F E T (Units.map f.toMonoidHom u) ν' :=
  TwistedElliptic.Coordinates.cocharacterValue_semilinear_of_eq F E T σ f hf ν ν' hν u

theorem eval_map (hs : IsSplitTorus (baseChanged F E T).toGrp)
    (σ : Gal(E/F)) (f : A →ₐ[F] B)
    (hf : ∀ x, f (algebraMap E A x) = algebraMap E B (σ x))
    (x : Additive Aˣ ⊗[Z.{u}] Lat F E T) :
    TwistedElliptic.Coordinates.evalEquiv F E T B hs (TensorProduct.map (unitLinear f.toRingHom) (action F E T σ) x) =
      Additive.ofMul (Lie.affineMap T.toGrp f (TwistedElliptic.Coordinates.evalEquiv F E T A hs x).toMul) := by
  exact tensor_eval (TwistedElliptic.Coordinates.evalEquiv F E T A hs) (TwistedElliptic.Coordinates.evalEquiv F E T B hs) (unitLinear f.toRingHom)
    (action F E T σ) (Lie.affineMap T.toGrp f)
    (value F E T) (value F E T)
    (TwistedElliptic.Coordinates.evalEquiv_tmul F E T A hs) (TwistedElliptic.Coordinates.evalEquiv_tmul F E T B hs)
    (Units.map f.toMonoidHom) (cocharacterLattice.galoisRepresentation F E T σ)
    (fun _ => rfl) (fun _ => rfl)
    (fun u ν => value_map F E T σ f hf u ν _ rfl) x

end Evaluation

variable (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hs : IsSplitTorus (baseChanged F E T).toGrp)

abbrev AP := Lie.AffinePoints T.toGrp (E ⊗[F] Adeles F)
abbrev LP (p : Pl F) := LocalPoints F (K F p) T
abbrev conj := TensorGaloisPoint.conjugate F E (Adeles F) T.toGrp

/-- The conjugate projections at finite level. -/
def proj (p : Pl F) (g : Gal(E/F)) : AP F E T →* LP F T p :=
  Lie.affineMap T.toGrp (atPlace F E p g)

omit [NumberField E] in
theorem proj_conj (p : Pl F) (g h : Gal(E/F)) (x : AP F E T) :
    proj F E T p g (conj F E T h x) = proj F E T p (g * h) x := by
  have he : (atPlace F E p g).comp (TensorGaloisPoint.coefficientConjugate F E (Adeles F) h) =
      atPlace F E p (g * h) := by
    apply AlgHom.ext
    intro z
    induction z with
    | tmul a b => rfl
    | add _ _ hx hy => rw [map_add, hx, hy, map_add]
  exact (Lie.affineMap_comp T.toGrp _ (atPlace F E p g) x).symm.trans
    (congrArg (fun f => Lie.affineMap T.toGrp f x) he)

abbrev globalEval := TwistedElliptic.Coordinates.evalEquiv F E T (E ⊗[F] Adeles F) hs

def locEval (p : Pl F) : Additive (Ω F p)ˣ ⊗[Z.{u}] Lat F E T ≃ₗ[Z.{u}] Additive (LP F T p) :=
  letI : Algebra E (Ω F p) := (j F E p).toAlgebra
  letI : IsScalarTower F E (Ω F p) :=
    IsScalarTower.of_algebraMap_eq fun x => ((j F E p).commutes x).symm
  TwistedElliptic.Coordinates.evalEquiv F E T (Ω F p) hs

omit [NumberField E] in
theorem eval_at (p : Pl F) (g : Gal(E/F)) (x : Additive (E ⊗[F] Adeles F)ˣ ⊗[Z.{u}] Lat F E T) :
    locEval F E T hs p (tAt F E (action F E T) p g x) =
      Additive.ofMul (proj F E T p g (globalEval F E T hs x).toMul) := by
  let : Algebra E (Ω F p) := (j F E p).toAlgebra
  let : IsScalarTower F E (Ω F p) :=
    IsScalarTower.of_algebraMap_eq fun x => ((j F E p).commutes x).symm
  exact eval_map F E T hs g (atPlace F E p g) (by
    intro a
    change atPlace F E p g (a ⊗ₜ[F] (1 : Adeles F)) = j F E p (g a)
    rw [atPlace_tmul, map_one, map_one, mul_one]) x

abbrev IT (v : FinPl F) := IU F E v ⊗[Z.{u}] Lat F E T

def intEval (v : FinPl F) : IT F E T v →ₗ[Z.{u}] Additive (LP F T (.inl v)) :=
  (locEval F E T hs (.inl v)).toLinearMap ∘ₗ tInc F E (Lat F E T) v

/-- The subgroup used to impose the restricted product condition. -/
def integral (v : FinPl F) : Subgroup (LP F T (.inl v)) :=
  (LinearMap.range (intEval F E T hs v)).toAddSubgroup.toSubgroup

theorem intEval_injective (v : FinPl F) : Function.Injective (intEval F E T hs v) := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := coords F E T hs
  let := Fintype.ofFinite I
  exact (locEval F E T hs _).injective.comp (tInc_injective e F E (action F E T) v)

theorem eventually_proj (x : AP F E T) (g : Gal(E/F)) :
    ∀ᶠ v in cofinite, proj F E T (.inl v) g x ∈ integral F E T hs v := by
  obtain ⟨y, hy⟩ := (globalEval F E T hs).surjective (Additive.ofMul x)
  filter_upwards [eventually_tAt F E (action F E T) y g] with v hv
  obtain ⟨z, hz⟩ := hv
  refine ⟨z, ?_⟩
  change locEval F E T hs (.inl v) (tInc F E (Lat F E T) v z) = Additive.ofMul _
  rw [hz, eval_at, hy]
  rfl

variable [IsGalois F E]

omit [NumberField E] in
theorem eval_act (p : Pl F) (τ : Γ F p) (x : Additive (Ω F p)ˣ ⊗[Z.{u}] Lat F E T) :
    locEval F E T hs p (tAct F E (action F E T) p τ x) =
      Additive.ofMul (τ • (locEval F E T hs p x).toMul) :=
  letI : Algebra E (Ω F p) := (j F E p).toAlgebra
  letI : IsScalarTower F E (Ω F p) :=
    IsScalarTower.of_algebraMap_eq fun x => ((j F E p).commutes x).symm
  eval_map F E T hs (d F E p τ) (τ.restrictScalars F).toAlgHom
    (fun a => (d_apply F E p τ a).symm) x

omit [NumberField E] in
theorem act_proj (p : Pl F) (τ : Γ F p) (g : Gal(E/F)) (x : AP F E T) :
    τ • proj F E T p g x = proj F E T p (d F E p τ * g) x := by
  let f := (τ.restrictScalars F).toAlgHom
  have he : f.comp (atPlace F E p g) = atPlace F E p (d F E p τ * g) := by
    apply AlgHom.ext
    intro z
    induction z with
    | tmul a b =>
      change τ (atPlace F E p g (a ⊗ₜ[F] b)) = _
      rw [atPlace_tmul, atPlace_tmul, map_mul, τ.commutes, AlgEquiv.mul_apply, d_apply]
    | add _ _ hx hy => rw [map_add, hx, hy, map_add]
  exact (Lie.affineMap_comp T.toGrp (atPlace F E p g) f x).symm.trans
    (congrArg (fun u => Lie.affineMap T.toGrp u x) he)

include hs in
theorem proj_ext {x y : AP F E T} (h : ∀ p g, proj F E T p g x = proj F E T p g y) : x = y := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := coords F E T hs
  let := Fintype.ofFinite I
  apply Additive.ofMul.injective
  apply (globalEval F E T hs).symm.injective
  apply tAt_ext e F E (action F E T)
  intro p g
  apply (locEval F E T hs p).injective
  rw [eval_at, eval_at, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact congrArg Additive.ofMul (h p g)

theorem proj_glue (f : ∀ p, Gal(E/F) → LP F T p)
    (he : ∀ p (τ : Γ F p) g, τ • f p g = f p (d F E p τ * g))
    (hi : ∀ᶠ v in cofinite, ∀ g, f (.inl v) g ∈ integral F E T hs v) :
    ∃ x : AP F E T, ∀ p g, proj F E T p g x = f p g := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := coords F E T hs
  let := Fintype.ofFinite I
  let y (p : Pl F) (g : Gal(E/F)) := (locEval F E T hs p).symm (Additive.ofMul (f p g))
  have hye (p) (τ : Γ F p) (g) : tAct F E (action F E T) p τ (y p g) =
      y p (d F E p τ * g) := by
    apply (locEval F E T hs p).injective
    dsimp only [y]
    rw [eval_act, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact congrArg Additive.ofMul (he p τ g)
  have hyi : ∀ᶠ v in cofinite, ∀ g, y (.inl v) g ∈ LinearMap.range (tInc F E (Lat F E T) v) := by
    filter_upwards [hi] with v hv
    intro g
    obtain ⟨z, hz⟩ := hv g
    exact ⟨z, (locEval F E T hs (.inl v)).eq_symm_apply.mpr hz⟩
  obtain ⟨x, hx⟩ := tAt_glue e F E (action F E T) y hye hyi
  refine ⟨(globalEval F E T hs x).toMul, fun p g => ?_⟩
  apply Additive.ofMul.injective
  rw [← eval_at, hx]
  exact LinearEquiv.apply_symm_apply _ _

end Langlands.Stabilization.Elliptic.AdelicLocalization
