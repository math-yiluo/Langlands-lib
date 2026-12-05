import Langlands.Geometry.Building.ChevalleyCoordinateJumps
import Langlands.Geometry.Building.UnitaryChevalleyDepths

/-! # Affine jumps at the Chevalley point of a simple-root fiber -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.FieldTheory

namespace Langlands.Geometry.Building.RootUnitaryCoordinatesOn

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {Z : GroupScheme (Spec (CommRingCat.of k))}
  {i i' : S.toGrp ⟶ G} {j : Z ⟶ G} {s : S.toGrp ⟶ Z} {a : characterLattice S}
  {E L : Type u} [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
  [IsScalarTower k E L] [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]

/-- Change the split-torus inclusion along an equality, keeping the coordinate fields fixed. -/
def congrInclusion (h : i = i') (R : RootUnitaryCoordinatesOn i j s a E L) :
    RootUnitaryCoordinatesOn i' j s a E L := h ▸ R

@[simp]
theorem coe_congrInclusion_equiv (h : i = i') (R : RootUnitaryCoordinatesOn i j s a E L)
    (p : SU3Root.rationalParameters E L) :
    ((R.congrInclusion h).equiv p : rationalPoints G) = R.equiv p := by
  subst i'
  rfl

end Langlands.Geometry.Building.RootUnitaryCoordinatesOn

namespace Langlands.GroupScheme.SimpleRootFiber

open Langlands.Geometry.Building

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
  (f : B.S ⟶ T) (j : T.toGrp ⟶ G)

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) T
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange bK) G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) j
local notation "i" => CommGroupScheme.groupHom f ≫ j

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

variable {J : Type u} [Finite J]
  {P : RootDatum J
    (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))}
  (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) P)
  (hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j))
  (hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
  [P.IsReduced]
  (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter (CommGroupScheme.groupHom f ≫ j) ν)
  [FiniteDimensional k K]
  (hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
  (hi : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j))
  [IsGalois k K] (hjc : IsClosedSubgroup j) [Smooth G.X.hom]
  {a : characterLattice B.S} (ha : a ∈ simpleRelativeRoots (CommGroupScheme.groupHom f ≫ j) ν)
  (h2a : 2 • a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j))
  [Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left]

local notation "D" => fiberPinning k K f j hP hf hcent hT ν hν hGK hi
local notation "β" => baseRoot k K f j hP hf hcent hT ν hν hGK hi ha
local notation "γ" => pairRoot k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a

variable (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)
  (hiEq : CommGroupScheme.groupHom f ≫ j = B.i)

set_option maxHeartbeats 800000 in
/-- The extended, ordinary, and doubled-root jumps at the Chevalley point of a
multipliable simple fiber are given by the unitary coordinate lattices. -/
theorem unitaryChevalleyFiberJumps
    (hProd : SplitRelativeRootGroupProductStatement.{u})
    (hAdj : AdjacentSimpleRootSpecialLinearStatement.{u})
    (aB : relativeRoots B.i) (haB : aB.val = a)
    (h2B : 2 • aB.val ∈ relativeRoots B.i) :
    let hj : (torusCentralizer B.i).IsRepresentedBy (D).inclusion := hiEq ▸ hcent
    let x := B.chevalleyPoint hv hH D hj hjc
    let m := rootFieldMu j hH β γ
    let stepₐ := henselianValueStep hv hH (rootOrbitField k K j β)
    let step₂ₐ := henselianValueStep hv hH (rootOrbitField k K j γ)
    (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i aB →
      (ψ ∈ B.apartment.extendedAffineRoots ↔ ψ x - m / 2 ∈ valueLattice (stepₐ / 2)) ∧
      (ψ ∈ B.affineRoots ↔ ψ x - m / 2 ∈ valueLattice stepₐ)) ∧
    (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i ⟨2 • aB.val, h2B⟩ →
      (ψ ∈ B.affineRoots ↔ ψ x - m ∈ unitaryDoubleJumpLattice stepₐ step₂ₐ)) := by
  let hj : (torusCentralizer B.i).IsRepresentedBy (D).inclusion := hiEq ▸ hcent
  have hR : HasRelativeRootSystem i :=
    ArthurRelative.hasRelativeRootSystem B.isConnectedReductive hf
  let : Fintype (fiberSet k K f j hP hf hcent hT ν hν hGK hi a) := Fintype.ofFinite _
  let C := fiberSU3Coordinates k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a hR hProd hAdj
  have hn := fiberSU3Coordinates_weyl k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a hR hProd hAdj
  let : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left := hi.2.1.mono
  obtain ⟨nK, hext, hfix⟩ := exists_fiberSU3Coordinates_weyl_smul_splitChevalleyOrigin
    k K f j hP hf hcent hT ν hν hGK hi hjc ha h2a hR hProd hAdj hv hH
  have haR : a ∈ relativeRoots i := by
    rw [← haB, hiEq]
    exact aB.property
  have hdepth := C.val_positive_chevalleyPoint_of_split_fixed hv hH B D hj hjc hiEq rfl
    haR hn nK hext hfix
  let R : RootUnitaryCoordinatesOn B.i j (CommGroupScheme.groupHom f) a
      (rootOrbitField k K j γ) (rootOrbitField k K j β) := C.positive.congrInclusion hiEq
  rcases aB with ⟨aB, haBR⟩
  change aB = a at haB
  subst aB
  exact B.unitaryRootAffineJumps hv hH β γ ⟨a, haBR⟩ h2B R
    (B.chevalleyPoint hv hH D hj hjc) (by
      intro p
      rw [RootUnitaryCoordinatesOn.coe_congrInclusion_equiv]
      exact hdepth p)

end Langlands.GroupScheme.SimpleRootFiber
