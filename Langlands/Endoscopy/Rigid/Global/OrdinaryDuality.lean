import Langlands.Endoscopy.Rigid.Global.OrdinaryPair
import Langlands.Endoscopy.Rigid.Global.InflationRestriction
import Langlands.Endoscopy.Rigid.InflationRestrictionProof
import Langlands.Endoscopy.Rigid.Global.TorusDualityStatement
import Langlands.Endoscopy.Rigid.TorusTateNakayama.TateNakayamaMap

/-! # Ordinary global Tate–Nakayama and localization from rigid duality -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois LocalDuality
open GroupScheme.TorusPointsTensorGalois Representation
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] [NumberField F] (S : CommGroupScheme (Spec (CommRingCat.of F)))
  (ιF : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F) (hS : IsTorus S.toGrp)

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "Sv" => baseChanged F (Completion v) S

/-- The ordinary cohomology map at a place of the number field. -/
def ordinaryH1Localization : TorusH1 F K S → TorusH1 L M Sv :=
  (schemeCoefficientMap ιF v (ordinaryPair S).z).galoisLocalization

/-- Local Tate–Nakayama in the direction from cohomology to torsion coinvariants. -/
def localOrdinaryTate (h : IsTorus S.toGrp) : TorusH1 L M Sv ≃* TorusClasses L M Sv :=
  (exists_isTateNakayamaMap (isLocalInvariant_placeInvariant v) Sv
    (IsTorus.baseChange («K» := L) h)).choose

theorem localOrdinaryTate_spec :
    IsTateNakayamaMap (placeInvariant v) Sv (localOrdinaryTate S v hS) :=
  (exists_isTateNakayamaMap (isLocalInvariant_placeInvariant v) Sv
    (IsTorus.baseChange («K» := L) hS)).choose_spec

/-- Both local isomorphisms evaluate the same cup cochain on a lift of the
cocharacter class. -/
theorem localTorusFamily_ordinary {W : LocalExtensions F} (hW : W.IsCanonical)
    (y : YbarPlusTor («K» := M) (completionMap v (𝟙 S))) :
    localTorusFamily hW v (completedPair (ordinaryPair S) v) ((ordinaryPair_valid S hS).local v) y =
      schemeInflation (W v) (atCompletion v (ordinaryPair S).z)
        ((localOrdinaryTate S v hS).symm (Multiplicative.ofAdd
          (ordinaryPlusEquiv Sv M (q := completionMap v (𝟙 S))
            (_root_.CategoryTheory.Functor.map_id _ _) y))) := by
  have hq : completionMap v (𝟙 S) = 𝟙 Sv := _root_.CategoryTheory.Functor.map_id _ _
  obtain ⟨lam, hlam⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hmk : YbarPlus.mk (completionMap v (𝟙 S)) lam = y.val := hlam
  have hl : latticeMap (completionMap v (𝟙 S)) lam = lam := by
    rw [hq, KottwitzTransport.lattice_id]
  obtain ⟨N, hN⟩ := KottwitzFields.exists_level («K» := M) (S := Sv)
    (IsTorus.baseChange («K» := L) hS)
  let i : Level L M := ⟨N, 1⟩
  obtain ⟨c, hc⟩ := exists_isFundamentalCocycle (isLocalInvariant_placeInvariant v) i
  obtain ⟨x, ⟨z, hz, hx⟩, hi⟩ := (localTorusFamily_spec hW v).tateNakayama
    (completedPair (ordinaryPair S) v) ((ordinaryPair_valid S hS).local v)
    (ordinaryPair_completed_points S v hS) y lam
    ((congrArg (YbarPlus.mk (completionMap v (𝟙 S))) hl).trans hmk) i c hc hN
  obtain ⟨z', hz', he, hd⟩ := localOrdinaryTate_spec S v hS i c hc hN _ lam
    (ordinaryPlusEquiv_mk Sv M hq y lam hmk)
  rw [hi, hd]
  apply congrArg (schemeInflation (W v) (atCompletion v (ordinaryPair S).z))
  apply Subtype.ext
  exact hx.symm.trans (congrArg (Quotient.mk _) (Subtype.ext (hz.trans he.symm)))

variable {ιF} {T : Tower F}

/-- Ordinary global Tate–Nakayama with the localization formula at every place. -/
theorem ordinaryDuality (hc : CanonicalClassStatement.{u}) (ht : TorusDualityStatement.{u})
    (hT : T.Admissible ιF) (h : IsTorus S.toGrp) :
    ∃ N : OrdinaryTateMap ιF S, IsOrdinaryTate N ∧
      ∀ (v : Place F) (x : TorusPlusTor ιF (𝟙 S)),
        localOrdinaryTate S v h (ordinaryH1Localization S ιF v (N x).toMul) =
          Multiplicative.ofAdd (ordinaryLatticeLocalization S ιF v h x) := by
  obtain ⟨I, _, ho, _, _, hl⟩ := ht F ιF T hT (canonicalClass hc hT) (canonicalClass_spec hc hT)
    (canonicalGerbe hc hT) (canonicalGerbe_represents hc hT)
  obtain ⟨N, hN, hn⟩ := ho (ordinaryPair S) (ordinaryPair_valid S h)
  refine ⟨N, hN, fun v x => ?_⟩
  apply (localOrdinaryTate S v h).eq_symm_apply.mp
  apply Rigid.inflation_injective (canonicalLocals F v)
    (Z := pointSubgroup (AlgebraicClosure (Completion v)) (atCompletion v (ordinaryPair S).z))
  unfold ordinaryH1Localization
  rw [← localization_inflation (canonicalLocalizingMap hc hT v)]
  have hn' := hn x
  rw [ordinaryToRigid_id] at hn'
  refine (congrArg (schemeLocalization (ordinaryPair S).z (canonicalLocalizingMap hc hT v))
    hn'.symm).trans ?_
  exact (hl (canonicalLocals F) (canonicalLocals_spec F) v (canonicalLocalizingMap hc hT v)
    (ordinaryPair S) (ordinaryPair_valid S h) x).trans
      (localTorusFamily_ordinary S v h (canonicalLocals_spec F) _)

/-- Almost all ordinary localizations of a global torus class are trivial. -/
theorem ordinaryH1Localization_support (hc : CanonicalClassStatement.{u})
    (ht : TorusDualityStatement.{u}) (hT : T.Admissible ιF) (h : IsTorus S.toGrp)
    (a : TorusH1 F K S) : {w | ordinaryH1Localization S ιF w a ≠ 1}.Finite := by
  obtain ⟨N, _, hl⟩ := ordinaryDuality S hc ht hT h
  obtain ⟨x, hx⟩ := N.surjective (Additive.ofMul a)
  refine (ordinaryLatticeLocalization_support S ιF h x).subset fun w hw he => hw ?_
  change ordinaryLatticeLocalization S ιF w h x = 0 at he
  apply (localOrdinaryTate S w h).injective
  have hloc := hl w x
  rw [hx, he] at hloc
  rw [map_one]
  exact hloc

end Langlands.Endoscopy.Rigid.Global
