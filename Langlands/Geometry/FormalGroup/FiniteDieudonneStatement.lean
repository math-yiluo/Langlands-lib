import Langlands.Geometry.FormalGroup.FiniteDieudonneModule
import Langlands.Geometry.FormalGroup.DieudonneTangentStatement
import Langlands.GroupScheme.AffineHopfMorphism
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.RingTheory.Ideal.Cotangent
import WeilConjectures.AlgebraicGeometry.Morphisms.AbsoluteFrobenius

/-! # Finite Dieudonné theory over perfect fields -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Langlands

open GroupScheme.Cartier.FiniteDual GroupScheme.HomScheme

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of k)
local notation "W" => WittVector p k

/-- Finite locally free commutative groups of p-power exponent. -/
structure FinitePGroupScheme where
  G : CommGroupScheme S
  [finite : IsFinite G.X.hom]
  [flat : Flat G.X.hom]
  [fp : LocallyOfFinitePresentation G.X.hom]
  killed : ∃ n : ℕ, p ^ n • 𝟙 G = 0

attribute [instance] FinitePGroupScheme.finite FinitePGroupScheme.flat FinitePGroupScheme.fp
local notation "PG" => FinitePGroupScheme p k

namespace FinitePGroupScheme

variable {p k}

/-- The actual Cartier dual. -/
def dual (T : PG) : PG where
  G := schemeDual T.G
  finite := (schemeDual_finiteLocallyFree T.G).1
  flat := (schemeDual_finiteLocallyFree T.G).2.1
  fp := (schemeDual_finiteLocallyFree T.G).2.2
  killed := by
    obtain ⟨n, hn⟩ := T.killed
    refine ⟨n, ?_⟩
    rw [← schemeDualMap_nsmul_id, hn]
    exact map_zero schemeDualMapAdd

/-- Extension along a field map. -/
def baseChange (T : PG) (K : Type u) [Field K] [Algebra k K] : FinitePGroupScheme p K where
  G := (CommGroupScheme.baseChange (specBase k K)).obj T.G
  finite := show IsFinite (pullback.snd T.G.X.hom (specBase k K)) from inferInstance
  flat := show Flat (pullback.snd T.G.X.hom (specBase k K)) from inferInstance
  fp := show LocallyOfFinitePresentation (pullback.snd T.G.X.hom (specBase k K)) from inferInstance
  killed := by
    obtain ⟨n, hn⟩ := T.killed
    refine ⟨n, ?_⟩
    let B := CommGroupScheme.baseChange (specBase k K)
    rw [← B.map_id T.G, ← Functor.map_nsmul, hn, Functor.map_zero]

instance affine (T : PG) : IsAffine T.G.toGrp.X.left := isAffine_of_isFinite T.G.toGrp

/-- Augmentation ideal of the coordinate Hopf algebra. -/
def augmentation (T : PG) : Ideal (GroupScheme.AffineCoordinates.hopfAlgebra T.G.toGrp) :=
  RingHom.ker (Bialgebra.counitAlgHom k _).toRingHom

/-- Pullback on the augmentation ideal modulo its square. -/
def pullCotangent (T U : PG) (f : T.G ⟶ U.G) :
    U.augmentation.Cotangent →ₗ[k] T.augmentation.Cotangent :=
  let a := (GroupScheme.AffineHopfMorphism.pullback (CommGroupScheme.groupHom f)).hom
  Ideal.mapCotangent _ _ a.toAlgHom (by
    intro x hx
    exact (CoalgHomClass.counit_comp_apply a x).trans hx)

/-- Global sections of a module on the base in the coefficient convention of
`PDivisibleGroup.cotangentFunctor`. -/
def sectionsFunctor (k : Type u) [Field k] : (Spec (CommRingCat.of k)).Modules ⥤ ModuleCat.{u} k :=
  SheafOfModules.evaluation (Spec (CommRingCat.of k)).ringCatSheaf (Opposite.op ⊤) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

/-- The finite group's geometric cotangent space at the origin. -/
abbrev omega (T : PG) := (sectionsFunctor k).obj (GroupScheme.cotangentAtIdentity T.G.toGrp)

/-- The affine comparison between the two descriptions of the finite cotangent space. -/
def AffineCotangentComparison (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  ∃ e : ∀ T : FinitePGroupScheme p k, T.augmentation.Cotangent ≃ₗ[k] T.omega,
    ∀ (T U : FinitePGroupScheme p k) (f : T.G ⟶ U.G) (x : U.augmentation.Cotangent),
      e T (T.pullCotangent U f x) =
        (sectionsFunctor k).map (GroupScheme.cotangentMap (CommGroupScheme.groupHom f)) (e U x)

end FinitePGroupScheme

variable [CharP k p] [PerfectRing k p]

/-- Contravariant additive anti-equivalence, exact in both directions. -/
structure FiniteDieudonneRealization where
  obj : PG → FiniteDieudonneModule p k
  mapHom : ∀ T U : PG, (T.G ⟶ U.G) ≃+ (obj U).Hom (obj T)
  map_id : ∀ T, (mapHom T T (𝟙 T.G)).val = LinearMap.id
  map_comp : ∀ (T U Z : PG) (f : T.G ⟶ U.G) (g : U.G ⟶ Z.G),
    (mapHom T Z (f ≫ g)).val = (mapHom T U f).val.comp (mapHom U Z g).val
  essentiallySurjective : ∀ M : FiniteDieudonneModule p k, ∃ T, (obj T).Isomorphic M
  exact_iff : ∀ (T U Z : PG) (i : T.G ⟶ U.G) (q : U.G ⟶ Z.G),
    CommGroupScheme.AffineFppfShortExact i q ↔
      Function.Injective (mapHom U Z q).val ∧
      Function.Exact (mapHom U Z q).val (mapHom T U i).val ∧
      Function.Surjective (mapHom T U i).val
  order_eq : ∀ (T : PG) (x : PrimeSpectrum k),
    Module.rankAtStalk (R := k) ((algΓ (CommRingCat.of k)).obj T.G.X).unop x =
      p ^ (Module.length W (obj T).X).toNat
  etale_iff : ∀ T, Etale T.G.X.hom ↔ Function.Bijective (obj T).F

namespace FiniteDieudonneRealization

variable {p k}

private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

/-- Natural cotangent comparison on actual finite groups. -/
def CompatibleWithCotangent (D : FiniteDieudonneRealization p k) : Prop :=
  ∃ e : ∀ T : PG, (D.obj T).FrobeniusQuotient ≃ₗ[k] T.augmentation.Cotangent,
    ∀ (T U : PG) (f : T.G ⟶ U.G) (x : (D.obj U).X),
      e T ((LinearMap.range (D.obj T).F).mkQ ((D.mapHom T U f).val x)) =
        T.pullCotangent U f (e U ((LinearMap.range (D.obj U).F).mkQ x))

/-- A natural base change identification respecting both semilinear operators. -/
def IsBaseChange (D : FiniteDieudonneRealization p k) {K : Type u}
    [Field K] [CharP K p] [PerfectRing K p] [Algebra k K] (D' : FiniteDieudonneRealization p K) :
    letI : Algebra W (WittVector p K) := (WittVector.map (algebraMap k K)).toAlgebra
    (∀ T : PG, (WittVector p K ⊗[W] (D.obj T).X) ≃ₗ[WittVector p K]
      (D'.obj (T.baseChange K)).X) → Prop :=
  letI : Algebra W (WittVector p K) := (WittVector.map (algebraMap k K)).toAlgebra
  fun e =>
    (∀ (T : PG) (x : (D.obj T).X),
      e T (1 ⊗ₜ[W] (D.obj T).F x) = (D'.obj (T.baseChange K)).F (e T (1 ⊗ₜ[W] x)) ∧
      e T (1 ⊗ₜ[W] (D.obj T).V x) = (D'.obj (T.baseChange K)).V (e T (1 ⊗ₜ[W] x))) ∧
    ∀ (T U : PG) (f : T.G ⟶ U.G) (x : (D.obj U).X),
      e T (1 ⊗ₜ[W] (D.mapHom T U f).val x) =
        (D'.mapHom (T.baseChange K) (U.baseChange K)
          ((CommGroupScheme.baseChange (specBase k K)).map f)).val (e U (1 ⊗ₜ[W] x))

/-- Extension along the Witt map of any extension of perfect fields. -/
def CompatibleWithBaseChange (D : FiniteDieudonneRealization p k) {K : Type u}
    [Field K] [CharP K p] [PerfectRing K p] [Algebra k K] (D' : FiniteDieudonneRealization p K) : Prop :=
  ∃ e, D.IsBaseChange D' e

/-- The pullback along relative Frobenius is the linearization of `F` under
base change along the coefficient Frobenius. The first projection specifies
the relative group map by the universal property of the pullback. -/
def CompatibleWithFrobenius (D : FiniteDieudonneRealization p k) : Prop :=
  letI : Algebra k k := (frobenius k p).toAlgebra
  letI : Algebra W W := (WittVector.map (algebraMap k k)).toAlgebra
  letI : Module W W := Algebra.toModule
  ∃ e, D.IsBaseChange D e ∧
    ∀ T : PG, ∃ (h : (p : Γ(T.G.X.left, ⊤)) = 0) (r : T.G ⟶ (T.baseChange k).G),
      r.toMul.hom.hom.left ≫ pullback.fst T.G.X.hom (specBase k k) =
        T.G.X.left.iterateFrobenius (Fact.out : p.Prime) h 1 ∧
      ∀ x : (D.obj T).X, (D.mapHom T (T.baseChange k) r).val (e T (1 ⊗ₜ[W] x)) = (D.obj T).F x

local notation "L" => FractionRing (WittVector p k)

/-- The target for torsion duality, the Witt fraction field modulo the integral lattice. -/
abbrev TorsionValues (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :=
  FractionRing (WittVector p k) ⧸ LinearMap.range
    (Algebra.linearMap (WittVector p k) (FractionRing (WittVector p k)))

/-- Class of a fraction modulo the Witt ring. -/
def fractionClass : L →ₗ[W] TorsionValues p k :=
  (LinearMap.range (Algebra.linearMap W L)).mkQ

/-- Natural torsion duality. The two adjoint identities are tested on fraction
representatives. The exactness clause concerns only finite Cartier duals. -/
def CompatibleWithDual (D : FiniteDieudonneRealization p k) : Prop :=
  (∀ (T U Z : PG) (i : T.G ⟶ U.G) (q : U.G ⟶ Z.G),
    CommGroupScheme.AffineFppfShortExact i q →
      CommGroupScheme.AffineFppfShortExact (schemeDualMap q) (schemeDualMap i)) ∧
  ∃ e : ∀ T : PG, (D.obj T.dual).X ≃ₗ[W] ((D.obj T).X →ₗ[W] TorsionValues p k),
    (∀ (T : PG) (y : (D.obj T.dual).X) (x : (D.obj T).X) (z : L),
      (e T y ((D.obj T).V x) = fractionClass z →
        e T ((D.obj T.dual).F y) x = fractionClass (WittVector.FractionRing.frobenius p k z)) ∧
      (e T y ((D.obj T).F x) = fractionClass z →
        e T ((D.obj T.dual).V y) x = fractionClass ((WittVector.FractionRing.frobenius p k).symm z))) ∧
    ∀ (T U : PG) (f : T.G ⟶ U.G) (y : (D.obj T.dual).X),
      e U ((D.mapHom U.dual T.dual (schemeDualMap f)).val y) =
        (e T y).comp (D.mapHom T U f).val

end FiniteDieudonneRealization

/-- A single finite contravariant realization for each perfect field, with all
comparisons on that family. -/
def FiniteDieudonneStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ D : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], FiniteDieudonneRealization p k,
      (∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], (D k).CompatibleWithFrobenius) ∧
      (∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], (D k).CompatibleWithDual) ∧
      (∀ (k K : Type u) [Field k] [Field K] [CharP k p] [CharP K p]
        [PerfectRing k p] [PerfectRing K p] [Algebra k K],
        (D k).CompatibleWithBaseChange (D K)) ∧
      ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
        (D k).CompatibleWithCotangent ∧ FinitePGroupScheme.AffineCotangentComparison p k

end Langlands
