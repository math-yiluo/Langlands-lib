import Langlands.GroupScheme.AlgebraicFundamentalGroup
import Langlands.Endoscopy.LocalDuality.Components
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings

/-! # The global Kottwitz group of a regular elliptic centralizer -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.LocalDuality Galois NumberField IsDedekindDomain Multiplicative

set_option autoImplicit false

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

/-- Galois action on the character module of the dual maximal torus. -/
abbrev torusAction := cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) a.torus

/-- Galois action on the character module of the centre of the dual group. -/
abbrev centreAction := a.galoisRepresentation (AlgebraicClosure F)

/-- Galois action on the character module of the dual of the preimage torus `T₁`. -/
abbrev scAction := cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) a.scTorus

/-- Ellipticity in the form `X_*(T̂₁)^Γ = 0`. -/
def IsEllipticTorus : Prop :=
  ∀ f : a.scLattice (AlgebraicClosure F) →ₗ[ℤ] ℤ,
    (∀ σ x, f (scAction a σ x) = f x) → f = 0

/-- The inclusion of the fixed dual centre into the fixed dual torus. -/
def centreInTorus : fixedDual (centreAction a) →* fixedDual (torusAction a) where
  toFun z := ⟨z.val.comp (a.projection (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative,
    fun σ x => z.property σ (a.projection (AlgebraicClosure F) x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction to the cocharacters of `T₁`, on all complex points. -/
def toScDual : (Multiplicative (a.lattice (AlgebraicClosure F)) →* ℂˣ) →*
    (Multiplicative (a.scLattice (AlgebraicClosure F)) →* ℂˣ) where
  toFun z := z.comp (a.corootMap (AlgebraicClosure F)).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction to `T₁` on Galois fixed points. -/
def fixedToSc : fixedDual (torusAction a) →* fixedDual (scAction a) where
  toFun z := ⟨toScDual a z.val, by
    intro σ x
    change z.val (ofAdd (a.corootMap (AlgebraicClosure F) (scAction a σ x))) =
      z.val (ofAdd (a.corootMap (AlgebraicClosure F) x))
    rw [← a.corootMap_galois]
    exact z.property σ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Fixed points on `T̂₁` admitting a lift to `T̂` fixed by the given local Galois group. -/
def liftableAt {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F)) :
    Subgroup (fixedDual (scAction a)) :=
  ((fixedDual ((torusAction a).comp d)).map (toScDual a)).comap (fixedDual (scAction a)).subtype

/-- Kottwitz §4.6 in the elliptic case, in the coordinates of §6.5. Complex places
have trivial absolute Galois group, so the local conditions use finite and real places. -/
def kottwitzGroup [NumberField F] : Subgroup (fixedDual (scAction a)) :=
  (⨅ v : HeightOneSpectrum (𝓞 F), liftableAt a
    (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))) ⊓
  (⨅ w : {w : InfinitePlace F // w.IsReal}, liftableAt a
    (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1)))

/-- Restriction of a globally fixed point has the original point as a lift everywhere. -/
def torusToKottwitz [NumberField F] : fixedDual (torusAction a) →* kottwitzGroup a :=
  (fixedToSc a).codRestrict _ fun z => by
    have h (Δ : Type) [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F)) :
        fixedToSc a z ∈ liftableAt a d :=
      ⟨z.val, fun σ x => z.property (d σ) x, rfl⟩
    exact ⟨Subgroup.mem_iInf.mpr fun _ => h _ _, Subgroup.mem_iInf.mpr fun _ => h _ _⟩

/-- Finiteness of the elliptic group and exactness through the middle component group
in the sequence on p. 395. The two homomorphisms are specified on every representative. -/
def KottwitzGroupStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsEllipticTorus a →
    Finite (fixedDual (scAction a)) ∧ Function.Bijective (component (scAction a)) ∧
    Finite (kottwitzGroup a) ∧ Finite (Components (centreAction a)) ∧
    Finite (Components (torusAction a)) ∧
    ∃ (i : Components (centreAction a) →* Components (torusAction a))
      (p : Components (torusAction a) →* kottwitzGroup a),
      (∀ z, i (component (centreAction a) z) = component (torusAction a) (centreInTorus a z)) ∧
      (∀ t, p (component (torusAction a) t) = torusToKottwitz a t) ∧
      Function.Injective i ∧ i.range = p.ker

end Langlands.Stabilization.Elliptic
