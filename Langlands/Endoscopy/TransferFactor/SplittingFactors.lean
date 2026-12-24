import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.LinearAlgebra.RootDatumZeroFace

/-! # The splitting cocycle in terms of corrected representatives -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Splitting

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "b" => algebraBaseMap F K
local notation "BC" => GroupScheme.baseChange b
local notation "BTC" => CommGroupScheme.baseChange b
local notation "coeff" => CommAlgCat.of F K

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

variable [IsAffineHom G.X.hom]

local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable (d : GaloisPinningData F K G)

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "pin" => d.toSplitPinning
local instance : Mono (pin).inclusion.hom.hom.left := (pin).isMaximalTorus.2.1.mono

variable {i : T.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e e' : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}

/-- Corrected representatives as coefficient points of the original group. -/
def factor (n : (pin).rootDatum.weylGroup → normalizerPoints (pin).inclusion)
    (A : d.rootIndex → Kˣ) (w : (pin).rootDatum.weylGroup) : affinePoints G coeff :=
  basePoints F K G (corrected (pin) n A w)

theorem factor_eq (n : (pin).rootDatum.weylGroup → normalizerPoints (pin).inclusion)
    (A : d.rootIndex → Kˣ) (w : (pin).rootDatum.weylGroup) :
    factor d n A w = embed d (torusPart (pin) A w) * basePoints F K G (n w).val :=
  map_mul (basePoints F K G) _ _

theorem factor_mul (n : (pin).rootDatum.weylGroup → normalizerPoints (pin).inclusion)
    (hn : IsCanonicalTitsSection (pin) n) (A B : d.rootIndex → Kˣ)
    (hA : ∀ j, A (d.rootDatum.reflectionPerm j j) = -A j)
    (u v : (pin).rootDatum.weylGroup) (hu : weylAction (pin).inclusion (n u) = u.val.weightEquiv)
    (hB : ∀ j, B j = A (u.val.indexEquiv j)) :
    factor d n A u * factor d n B v = factor d n A (u * v) := by
  rw [factor, factor, factor, ← map_mul, corrected_mul _ n hn A B hA u v hu hB]

theorem transported_injective (e : (pin).torus ≅ (BTC).obj T) :
    Function.Injective (transportedRoot d e) := by
  intro j k h
  exact (pin).rootDatum.root.injective ((cancel_epi e.inv).mp h)

theorem transported_neg (e : (pin).torus ≅ (BTC).obj T) (j : d.rootIndex) :
    transportedRoot d e (d.rootDatum.reflectionPerm j j) = -transportedRoot d e j := by
  change e.inv ≫ d.rootDatum.root (d.rootDatum.reflectionPerm j j) = -(e.inv ≫ d.rootDatum.root j)
  rw [d.rootDatum.root_eq_neg_iff.mpr rfl, Preadditive.comp_neg]

variable [LocallyOfFiniteType G.X.hom]

theorem gal_pos (hd : IsRationalSplitting d) (σ : K ≃ₐ[F] K) (j : d.rootIndex) :
    (pin).base.IsPos ((d.galoisAction σ).indexEquiv j) ↔ (pin).base.IsPos j :=
  Langlands.LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based
    (pin).base (d.galoisAction σ) (hd.1 σ) j

theorem gal_coroot (σ : K ≃ₐ[F] K) (j : d.rootIndex) :
    cocharacterLattice.galoisRepresentation F K d.torus σ ((pin).rootDatum.coroot j) =
      (pin).rootDatum.coroot ((d.galoisAction σ).indexEquiv j) := by
  have hc := RootPairing.Hom.coroot_coweightMap_apply _ _ j (d.galoisAction σ⁻¹).toHom
  change cocharacterLattice.galoisRepresentation F K d.torus (σ⁻¹)⁻¹
    ((pin).rootDatum.coroot j) = (pin).rootDatum.coroot ((d.galoisAction σ⁻¹).indexEquiv.symm j) at hc
  rw [inv_inv, map_inv] at hc
  exact hc

theorem smul_factor (hd : IsRationalSplitting d)
    (n : (pin).rootDatum.weylGroup → normalizerPoints (pin).inclusion)
    (σ : K ≃ₐ[F] K) (u v : (pin).rootDatum.weylGroup)
    (hv : v.val = d.galoisAction σ * u.val * (d.galoisAction σ)⁻¹)
    (hn : σ • basePoints F K G (n u).val = basePoints F K G (n v).val)
    (A B : d.rootIndex → Kˣ)
    (hB : ∀ j, B ((d.galoisAction σ).indexEquiv j) = Units.map σ.toMonoidHom (A j)) :
    σ • factor d n A u = factor d n B v := by
  rw [factor_eq, factor_eq, smul_mul', hn, embed_apply, embed_apply, smul_target]
  congr 2
  let f := ((MulDistribMulAction.toMulEquiv (affinePoints d.torus.toGrp coeff) σ).toMonoidHom).comp
    (basePoints F K d.torus.toGrp).toMonoidHom
  change f _ = (basePoints F K d.torus.toGrp).toMonoidHom _
  have he (j : d.rootIndex) : (v⁻¹).val.indexEquiv ((d.galoisAction σ).indexEquiv j) =
      (d.galoisAction σ).indexEquiv ((u⁻¹).val.indexEquiv j) := by
    change (v.val⁻¹ * d.galoisAction σ).indexEquiv j = (d.galoisAction σ * u.val⁻¹).indexEquiv j
    rw [hv]
    congr 2
    group
  unfold torusPart
  rw [MonoidHom.map_finprod f (Set.toFinite _),
    MonoidHom.map_finprod (basePoints F K d.torus.toGrp).toMonoidHom (Set.toFinite _)]
  simp only [MonoidHom.map_finprod_Prop]
  conv_rhs => rw [← finprod_comp_equiv (d.galoisAction σ).indexEquiv]
  refine finprod_congr fun j => finprod_congr_Prop ?_ (fun _ => ?_)
  · rw [he, gal_pos d hd, gal_pos d hd]
  · change σ • eval d.torus ((pin).rootDatum.coroot j) (A j) =
      eval d.torus ((pin).rootDatum.coroot _) _
    rw [smul_eval, gal_coroot d, hB]

variable [Infinite K]

/-- The inverse Galois image of a transported root has pinned index σ⁻¹ w⁻¹ j.
As the pinned action preserves the base, its negativity is detected by w⁻¹ j. -/
theorem inverse_negative (hd : IsRationalSplitting d) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (σ : K ≃ₐ[F] K)
    (g : normalizerPoints (pin).inclusion) (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h) = basePoints F K G g.val * embed d t)
    (w : (pin).rootDatum.weylGroup) (hw : weylAction (pin).inclusion g = w.val.weightEquiv)
    (j : d.rootIndex) :
    (¬ (pin).base.IsPos ((w⁻¹).val.indexEquiv j)) ↔
      ∀ k, transportedRoot d e k =
        characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e j) →
          ¬ (pin).base.IsPos k := by
  let k := (d.galoisAction σ).indexEquiv.symm (w.val.indexEquiv.symm j)
  have hk := root_transport d hi he he σ g t hg w hw k
  dsimp only [k] at hk
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hk
  have hk' : transportedRoot d e k =
      characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e j) := by
    rw [← hk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hp := gal_pos d hd σ k
  dsimp only [k] at hp
  rw [Equiv.apply_symm_apply] at hp
  change (¬ (pin).base.IsPos (w.val.indexEquiv.symm j)) ↔ _
  rw [hp]
  constructor
  · intro hneg k' heq
    rw [transported_injective d e (heq.trans hk'.symm)]
    exact hneg
  · exact fun hneg => hneg k hk'

theorem torusPart_eq (hd : IsRationalSplitting d) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (σ : K ≃ₐ[F] K)
    (g : normalizerPoints (pin).inclusion) (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h) = basePoints F K G g.val * embed d t)
    (w : (pin).rootDatum.weylGroup) (hw : weylAction (pin).inclusion g = w.val.weightEquiv)
    (a : splitCharacters F K T → Kˣ) :
    splittingTorusPart d a e σ = basePoints F K T.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom e.hom)
        (torusPart (pin) (a ∘ transportedRoot d e) w)) := by
  let f := (basePoints F K T.toGrp).toMonoidHom.comp
    (rationalPoints.map (CommGroupScheme.groupHom e.hom))
  symm
  refine map_product f (Equiv.refl d.rootIndex) (fun j => ?_) (fun j => ?_)
  · exact and_congr_right' (inverse_negative d hd hi he σ g t hg w hw j)
  · change _ = WeilGm.cocharacterValue F K T
      (CommGroupScheme.groupHom ((pin).rootDatum.coroot j ≫ e.hom)) K _
    rw [← eval_eq, eval_comp d, eval, MulEquiv.symm_apply_apply]
    rfl

theorem cocycle_eq (hd : IsRationalSplitting d) (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (σ : K ≃ₐ[F] K)
    (n : (pin).rootDatum.weylGroup → normalizerPoints (pin).inclusion)
    (w : (pin).rootDatum.weylGroup) (hw : weylAction (pin).inclusion (n w) = w.val.weightEquiv)
    (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h) = basePoints F K G (n w).val * embed d t)
    (a : splitCharacters F K T → Kˣ) :
    affinePointsTarget T.toGrp i coeff (splittingTorusPart d a e σ) *
      h * basePoints F K G (n w).val * (σ • h)⁻¹ =
    h * factor d n (a ∘ transportedRoot d e) w * (σ • h)⁻¹ := by
  rw [torusPart_eq d hd hi he σ (n w) t hg w hw a, conjugating d he, factor_eq]
  group

end Langlands.Endoscopy.TransferFactor.Splitting
