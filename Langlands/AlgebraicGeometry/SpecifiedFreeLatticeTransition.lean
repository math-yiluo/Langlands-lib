/-
The transition comparison uses the adjunction calculation in
`AlgebraicGeometry.ProEtale.CondensedRing.exists_comp_eq_upperStar_map_finiteFreeLattice`
in weil-conjectures (https://github.com/formal-arithmetic-geometry/weil-conjectures) at
commit a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/SixFunctors/ProEtale/ModuleObject/ChangeOfCoefficientsFreeDescent.lean`,
Copyright (c) 2026 Claude, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 3 December 2026, to keep the specified frames and compare
the entries of the original and extended transition maps.
-/
import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsFreeDescent
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeTransition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralReduction

/-!
# The entries of the transitions of a specified free lattice

An inclusion of coefficient rings is injective on the matrices of a lattice in
fixed bases. The transition entries of the descended lattice are consequently the
specified lifts of the transition entries in the larger coefficient ring.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
  (a : Λ ⟶ Λ') [IsMonHom a]

omit [IsCommMonObj Λ'] in
/-- The identification `Λ' ⊗ Λ_Vⁿ ≅ Λ'_Vⁿ` on the projections. -/
@[reassoc]
theorem extendScalarsFiniteFreeIso_hom_comp_π (V : Scheme.{u}) (n : ℕ) (i : Fin n) :
    (extendScalarsFiniteFreeIso a V n).hom ≫
        biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ' V)) i =
      (Mod.extendScalars (coefficientMap a V)).map
          (biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) i) ≫
        Iso.hom (X := (Mod.extendScalars (coefficientMap a V)).obj
          (Mod.regular (condensedRingObj Λ V))) (Mod.extendScalarsObjRegularIso (coefficientMap a V)) :=
  Mod.finiteFreeIsoMap_hom_comp_π _ _ n i

omit [IsCommMonObj Λ'] in
/-- The identification `Λ' ⊗ Λ_Vⁿ ≅ Λ'_Vⁿ` on the summands. -/
@[reassoc]
theorem ι_comp_extendScalarsFiniteFreeIso_inv (V : Scheme.{u}) (n : ℕ) (i : Fin n) :
    biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ' V)) i ≫
        (extendScalarsFiniteFreeIso a V n).inv =
      Iso.inv (X := (Mod.extendScalars (coefficientMap a V)).obj
          (Mod.regular (condensedRingObj Λ V))) (Mod.extendScalarsObjRegularIso (coefficientMap a V)) ≫
        (Mod.extendScalars (coefficientMap a V)).map
          (biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) i) :=
  Mod.ι_comp_finiteFreeIsoMap_inv _ _ n i

omit [IsCommMonObj Λ'] in
set_option maxHeartbeats 1300000 in
/-- The extension-of-scalars unit on a finite free module is monic if the coefficient
map is monic. -/
theorem mono_extendRestrict_unit_finiteFree [Mono a] (V : Scheme.{u}) (n : ℕ) :
    Mono ((Mod.extendRestrictAdjunction (coefficientMap a V)).unit.app
      (Mod.finiteFree (condensedRingObj Λ V) n)) := by
  have : Mono (coefficientMap a V) := (upperStarFromPoint V).map_mono a
  have hreg : Mono (Mod.regularHomComap (coefficientMap a V)) :=
    (Mod.forget _).mono_of_mono_map (by change Mono (coefficientMap a V); infer_instance)
  set u := (Mod.extendRestrictAdjunction (coefficientMap a V)).unit.app
      (Mod.finiteFree (condensedRingObj Λ V) n) ≫
    (Mod.comap (coefficientMap a V)).map (extendScalarsFiniteFreeIso a V n).hom with hu_def
  have hu (i : Fin n) : u ≫ (Mod.comap (coefficientMap a V)).map
      (biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ' V)) i) =
      biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) i ≫
        Mod.regularHomComap (coefficientMap a V) := by
    have hn := (Mod.extendRestrictAdjunction (coefficientMap a V)).unit.naturality
      (biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) i)
    simp only [Functor.id_map, Functor.comp_map] at hn
    rw [hu_def, Category.assoc, ← Functor.map_comp, extendScalarsFiniteFreeIso_hom_comp_π,
      Functor.map_comp, ← reassoc_of% hn,
      Mod.extendRestrictAdjunction_unit_app_regular_comp_comap_map]
  have : Mono u := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg ↦ ?_
    refine biproduct.hom_ext _ _ fun i ↦ ?_
    rw [zero_comp, ← cancel_mono (Mod.regularHomComap (coefficientMap a V)), zero_comp,
      Category.assoc, ← hu, reassoc_of% hg, zero_comp]
  exact mono_of_mono _ ((Mod.comap (coefficientMap a V)).map (extendScalarsFiniteFreeIso a V n).hom)

section BaseChange

variable {X V : Scheme.{u}} (p : V ⟶ X) {n : ℕ}
  {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
  (b : Mod.finiteFree (condensedRingObj Λ V) n ≅ (CondensedRing.upperStar Λ p).obj M)

/-- Extending scalars in a free basis gives a free basis for the pullback of
the extended module. -/
noncomputable def extendScalarsCoverBasis :
    Mod.finiteFree (condensedRingObj Λ' V) n ≅ (CondensedRing.upperStar Λ' p).obj
      ((Mod.extendScalars (coefficientMap a X)).obj M) :=
  (extendScalarsFiniteFreeIso a V n).symm ≪≫
    (Mod.extendScalars (coefficientMap a V)).mapIso b ≪≫ (pullIso a p).app M

set_option maxHeartbeats 1500000 in
/-- The extended basis identifies the original basis with the finite free unit
map into restriction of scalars. -/
theorem extendScalarsCoverBasis_unit :
    b.hom ≫ (CondensedRing.upperStar Λ p).map
        ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) =
      finiteFreeLatticeUpperStar a (extendScalarsCoverBasis a p b) := by
  have hunit : ((Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv M
      ((Mod.extendScalars (coefficientMap a X)).obj M)).symm
      ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) =
      𝟙 ((Mod.extendScalars (coefficientMap a X)).obj M) :=
    (Mod.extendRestrictAdjunction (coefficientMap a X)).homEquiv_symm_unit M
  have hpull : ((Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv
      ((CondensedRing.upperStar Λ p).obj M)
      ((CondensedRing.upperStar Λ' p).obj ((Mod.extendScalars (coefficientMap a X)).obj M))).symm
      ((CondensedRing.upperStar Λ p).map
          ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) ≫
        (comapUpperStarIso a p).inv.app ((Mod.extendScalars (coefficientMap a X)).obj M)) =
      (pullIso a p).hom.app M :=
    (pullIso_hom_app_comp_upperStar_map_homEquiv_symm a p (K := M)
        (L := (Mod.extendScalars (coefficientMap a X)).obj M)
        ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M)).symm.trans
      ((congrArg (fun t ↦ (pullIso a p).hom.app M ≫ (CondensedRing.upperStar Λ' p).map t)
          hunit).trans
        ((congrArg (fun t ↦ (pullIso a p).hom.app M ≫ t)
          ((CondensedRing.upperStar Λ' p).map_id _)).trans (Category.comp_id _)))
  have hE : (extendScalarsFiniteFreeIso a V n).hom ≫ (extendScalarsCoverBasis a p b).hom =
      (Mod.extendScalars (coefficientMap a V)).map b.hom ≫ (pullIso a p).hom.app M := by
    simp only [extendScalarsCoverBasis, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.hom_inv_id_assoc]
  have hL : finiteFreeLattice a (extendScalarsCoverBasis a p b) =
      b.hom ≫ (CondensedRing.upperStar Λ p).map
          ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) ≫
        (comapUpperStarIso a p).inv.app ((Mod.extendScalars (coefficientMap a X)).obj M) :=
    calc finiteFreeLattice a (extendScalarsCoverBasis a p b)
        = (Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv _ _
            ((Mod.extendScalars (coefficientMap a V)).map b.hom ≫ (pullIso a p).hom.app M) :=
          congrArg ((Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv _ _) hE
      _ = (Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv _ _
            ((Mod.extendScalars (coefficientMap a V)).map b.hom ≫
              ((Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv
                ((CondensedRing.upperStar Λ p).obj M)
                ((CondensedRing.upperStar Λ' p).obj
                  ((Mod.extendScalars (coefficientMap a X)).obj M))).symm
              ((CondensedRing.upperStar Λ p).map
                  ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) ≫
                (comapUpperStarIso a p).inv.app
                  ((Mod.extendScalars (coefficientMap a X)).obj M))) := by
          rw [hpull]; rfl
      _ = b.hom ≫ ((Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv
                ((CondensedRing.upperStar Λ p).obj M)
                ((CondensedRing.upperStar Λ' p).obj
                  ((Mod.extendScalars (coefficientMap a X)).obj M)))
              (((Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv
                ((CondensedRing.upperStar Λ p).obj M)
                ((CondensedRing.upperStar Λ' p).obj
                  ((Mod.extendScalars (coefficientMap a X)).obj M))).symm
              ((CondensedRing.upperStar Λ p).map
                  ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) ≫
                (comapUpperStarIso a p).inv.app
                  ((Mod.extendScalars (coefficientMap a X)).obj M))) :=
          (Mod.extendRestrictAdjunction (coefficientMap a V)).homEquiv_naturality_left _ _
      _ = b.hom ≫ (CondensedRing.upperStar Λ p).map
            ((Mod.extendRestrictAdjunction (coefficientMap a X)).unit.app M) ≫
          (comapUpperStarIso a p).inv.app ((Mod.extendScalars (coefficientMap a X)).obj M) :=
          congrArg (fun t ↦ b.hom ≫ t) (Equiv.apply_symm_apply _ _)
  exact (Iso.comp_inv_eq ((comapUpperStarIso a p).app
    ((Mod.extendScalars (coefficientMap a X)).obj M))).1 ((Category.assoc _ _ _).trans hL.symm)

end BaseChange

section Transition

-- The comparison lemmas for squares in `ChangeOfCoefficientsFreeDescent` are stated with the
-- Mathlib smallness instance for `Profinite`; using it here keeps the statements syntactically
-- equal to theirs, which keeps kernel checking of their instances cheap.
attribute [-instance] InternalAbelianSheafModule.comparison_essentiallySmall

variable {S V W P : Scheme.{u}} {f : V ⟶ S} {g : W ⟶ S} {p₁ : P ⟶ V} {p₂ : P ⟶ W}
  (hP : IsPullback p₁ p₂ f g) {n m : ℕ}
  {L : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ' S)}
  {M : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ S)}
  (e : Mod.finiteFree (condensedRingObj Λ' V) n ≅ (CondensedRing.upperStar Λ' f).obj L)
  (e' : Mod.finiteFree (condensedRingObj Λ' W) m ≅ (CondensedRing.upperStar Λ' g).obj L)
  (b : Mod.finiteFree (condensedRingObj Λ V) n ≅ (CondensedRing.upperStar Λ f).obj M)
  (b' : Mod.finiteFree (condensedRingObj Λ W) m ≅ (CondensedRing.upperStar Λ g).obj M)

/-- The transition over the overlap, viewed as a map between standard free modules
on the overlap. -/
noncomputable abbrev finiteFreeTransitionOnOverlap
    {N : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ S)}
    (β : Mod.finiteFree (condensedRingObj Λ V) n ≅ (CondensedRing.upperStar Λ f).obj N)
    (β' : Mod.finiteFree (condensedRingObj Λ W) m ≅ (CondensedRing.upperStar Λ g).obj N) :
    Mod.finiteFree (condensedRingObj Λ P) n ⟶ Mod.finiteFree (condensedRingObj Λ P) m :=
  (upperStarFiniteFreeIso Λ p₁ n).inv ≫ (finiteFreeTransition hP β β').hom ≫
    (upperStarFiniteFreeIso Λ p₂ m).hom

set_option maxHeartbeats 2600000 in
/-- If the pulled back lattice of `e`, followed by the comparison `κ`, is `c₁` followed by
the pulled back lattice of `e'`, then the extension of scalars of `c₁` is the transition
`T` of the bases through `κ'`. This reverses the adjunction calculation of
`exists_comp_eq_upperStar_map_finiteFreeLattice`. -/
private lemma extendScalars_map_eq_of_comp_eq_upperStar_map_finiteFreeLattice
    (κ : CondensedRing.upperStar Λ f ⋙ CondensedRing.upperStar Λ p₁ ≅
      CondensedRing.upperStar Λ g ⋙ CondensedRing.upperStar Λ p₂)
    (κ' : CondensedRing.upperStar Λ' f ⋙ CondensedRing.upperStar Λ' p₁ ≅
      CondensedRing.upperStar Λ' g ⋙ CondensedRing.upperStar Λ' p₂)
    (hκ : (comapUpperStarIso a p₁).hom.app ((CondensedRing.upperStar Λ' f).obj L) ≫
        (CondensedRing.upperStar Λ p₁).map ((comapUpperStarIso a f).hom.app L) ≫
        κ.hom.app ((Mod.comap (coefficientMap a S)).obj L) =
      (Mod.comap (coefficientMap a P)).map (κ'.hom.app L) ≫
        (comapUpperStarIso a p₂).hom.app ((CondensedRing.upperStar Λ' g).obj L) ≫
        (CondensedRing.upperStar Λ p₂).map ((comapUpperStarIso a g).hom.app L))
    (T : (CondensedRing.upperStar Λ' p₁).obj (Mod.finiteFree (condensedRingObj Λ' V) n) ⟶
      (CondensedRing.upperStar Λ' p₂).obj (Mod.finiteFree (condensedRingObj Λ' W) m))
    (hTe : (CondensedRing.upperStar Λ' p₁).map e.hom ≫ κ'.hom.app L =
      T ≫ (CondensedRing.upperStar Λ' p₂).map e'.hom)
    (c₁ : (CondensedRing.upperStar Λ p₁).obj (Mod.finiteFree (condensedRingObj Λ V) n) ⟶
      (CondensedRing.upperStar Λ p₂).obj (Mod.finiteFree (condensedRingObj Λ W) m))
    (hc : (CondensedRing.upperStar Λ p₁).map
          (finiteFreeLattice a e ≫ (comapUpperStarIso a f).hom.app L) ≫
        κ.hom.app ((Mod.comap (coefficientMap a S)).obj L) =
      c₁ ≫ (CondensedRing.upperStar Λ p₂).map
          (finiteFreeLattice a e' ≫ (comapUpperStarIso a g).hom.app L)) :
    (Mod.extendScalars (coefficientMap a P)).map c₁ ≫
        (pullIso a p₂).hom.app (Mod.finiteFree (condensedRingObj Λ W) m) ≫
        (CondensedRing.upperStar Λ' p₂).map (extendScalarsFiniteFreeIso a W m).hom =
      (pullIso a p₁).hom.app (Mod.finiteFree (condensedRingObj Λ V) n) ≫
        (CondensedRing.upperStar Λ' p₁).map (extendScalarsFiniteFreeIso a V n).hom ≫ T := by
  let θ := (CondensedRing.upperStar Λ p₂).map ((comapUpperStarIso a g).inv.app L) ≫
    (comapUpperStarIso a p₂).inv.app ((CondensedRing.upperStar Λ' g).obj L)
  have hx : ((CondensedRing.upperStar Λ p₁).map
        (finiteFreeLattice a e ≫ (comapUpperStarIso a f).hom.app L) ≫
      κ.hom.app ((Mod.comap (coefficientMap a S)).obj L)) ≫ θ =
      ((CondensedRing.upperStar Λ p₁).map (finiteFreeLattice a e) ≫
        (comapUpperStarIso a p₁).inv.app _) ≫
        (Mod.comap (coefficientMap a P)).map (κ'.hom.app L) := by
    have hinner : (CondensedRing.upperStar Λ p₁).map ((comapUpperStarIso a f).hom.app L) ≫
        κ.hom.app ((Mod.comap (coefficientMap a S)).obj L) ≫
        (CondensedRing.upperStar Λ p₂).map ((comapUpperStarIso a g).inv.app L) ≫
        (comapUpperStarIso a p₂).inv.app ((CondensedRing.upperStar Λ' g).obj L) =
        (comapUpperStarIso a p₁).inv.app ((CondensedRing.upperStar Λ' f).obj L) ≫
          (Mod.comap (coefficientMap a P)).map (κ'.hom.app L) := by
      rw [← cancel_epi ((comapUpperStarIso a p₁).hom.app ((CondensedRing.upperStar Λ' f).obj L)),
        Iso.hom_inv_id_app_assoc, reassoc_of% hκ, ← Functor.map_comp_assoc,
        Iso.hom_inv_id_app]
      simp
    simp only [θ, Functor.map_comp, Category.assoc]
    rw [hinner]
  have hy : (CondensedRing.upperStar Λ p₂).map
        (finiteFreeLattice a e' ≫ (comapUpperStarIso a g).hom.app L) ≫ θ =
      (CondensedRing.upperStar Λ p₂).map (finiteFreeLattice a e') ≫
        (comapUpperStarIso a p₂).inv.app _ := by
    simp only [θ, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (CondensedRing.upperStar Λ p₂)
      ((comapUpperStarIso a g).hom.app L), Iso.hom_inv_id_app]
    simp
  have h : ((Mod.extendRestrictAdjunction (coefficientMap a P)).homEquiv _ _).symm
      (((CondensedRing.upperStar Λ p₁).map
          (finiteFreeLattice a e ≫ (comapUpperStarIso a f).hom.app L) ≫
        κ.hom.app ((Mod.comap (coefficientMap a S)).obj L)) ≫ θ) =
      ((Mod.extendRestrictAdjunction (coefficientMap a P)).homEquiv _ _).symm
      ((c₁ ≫ (CondensedRing.upperStar Λ p₂).map
          (finiteFreeLattice a e' ≫ (comapUpperStarIso a g).hom.app L)) ≫ θ) := by
    rw [hc]
  rw [hx, Category.assoc c₁, hy, Adjunction.homEquiv_naturality_right_symm,
    (Mod.extendRestrictAdjunction (coefficientMap a P)).homEquiv_naturality_left_symm c₁,
    homEquiv_symm_upperStar_map_finiteFreeLattice,
    homEquiv_symm_upperStar_map_finiteFreeLattice, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, hTe] at h
  rw [← cancel_mono ((CondensedRing.upperStar Λ' p₂).map e'.hom)]
  simp only [Category.assoc]
  exact h.symm

set_option maxHeartbeats 400000 in
/-- Naturality of the comparison of the square carries the intertwining relation of the
transition `b` to `b'` along a map of modules `M ⟶ N`. -/
private lemma upperStar_map_comp_finiteFreeTransition
    {N : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ S)} (i : M ⟶ N) :
    (CondensedRing.upperStar Λ p₁).map (b.hom ≫ (CondensedRing.upperStar Λ f).map i) ≫
        (upperStarSquareComparison Λ hP.flip.toCommSq).hom.app N =
      (finiteFreeTransition hP b b').hom ≫
        (CondensedRing.upperStar Λ p₂).map (b'.hom ≫ (CondensedRing.upperStar Λ g).map i) := by
  have hT : (CondensedRing.upperStar Λ p₁).map b.hom ≫
        (upperStarSquareComparison Λ hP.flip.toCommSq).hom.app M =
      (finiteFreeTransition hP b b').hom ≫ (CondensedRing.upperStar Λ p₂).map b'.hom :=
    upperStar_map_hom_comp_finiteFreeTransition hP b b'
  have hn := (upperStarSquareComparison Λ hP.flip.toCommSq).hom.naturality i
  simp only [Functor.comp_map] at hn
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hn, reassoc_of% hT]

variable (inclusion : M ⟶ (Mod.comap (coefficientMap a S)).obj L)
  (hb : b.hom ≫ (CondensedRing.upperStar Λ f).map inclusion = finiteFreeLatticeUpperStar a e)
  (hb' : b'.hom ≫ (CondensedRing.upperStar Λ g).map inclusion = finiteFreeLatticeUpperStar a e')

set_option maxHeartbeats 800000 in
/-- The transition of the bases of `M` intertwines the lattices of the bases of `L` through
the comparison of the square, if the bases of `M` map to these lattices. -/
private lemma upperStar_map_finiteFreeLattice_comp_squareComparison
    (hb₀ : b.hom ≫ (CondensedRing.upperStar Λ f).map inclusion =
      finiteFreeLattice a e ≫ (comapUpperStarIso a f).hom.app L)
    (hb₀' : b'.hom ≫ (CondensedRing.upperStar Λ g).map inclusion =
      finiteFreeLattice a e' ≫ (comapUpperStarIso a g).hom.app L) :
    (CondensedRing.upperStar Λ p₁).map
        (finiteFreeLattice a e ≫ (comapUpperStarIso a f).hom.app L) ≫
      (upperStarSquareComparison Λ hP.flip.toCommSq).hom.app
        ((Mod.comap (coefficientMap a S)).obj L) =
      (finiteFreeTransition hP b b').hom ≫ (CondensedRing.upperStar Λ p₂).map
        (finiteFreeLattice a e' ≫ (comapUpperStarIso a g).hom.app L) :=
  (congrArg (fun t ↦ (CondensedRing.upperStar Λ p₁).map t ≫
      (upperStarSquareComparison Λ hP.flip.toCommSq).hom.app
        ((Mod.comap (coefficientMap a S)).obj L)) hb₀).symm.trans
    ((upperStar_map_comp_finiteFreeTransition hP b b' inclusion).trans
      (congrArg (fun t ↦ (finiteFreeTransition hP b b').hom ≫
        (CondensedRing.upperStar Λ p₂).map t) hb₀'))

include hb hb' in
set_option maxHeartbeats 1300000 in
private lemma extendScalars_map_finiteFreeTransition :
    (Mod.extendScalars (coefficientMap a P)).map (finiteFreeTransition hP b b').hom ≫
        (pullIso a p₂).hom.app _ ≫
        (CondensedRing.upperStar Λ' p₂).map (extendScalarsFiniteFreeIso a W m).hom =
      (pullIso a p₁).hom.app _ ≫
        (CondensedRing.upperStar Λ' p₁).map (extendScalarsFiniteFreeIso a V n).hom ≫
        (finiteFreeTransition hP e e').hom := by
  -- Unfolding by rewriting keeps the kernel check small; a direct conversion does not.
  have hb₀ : b.hom ≫ (CondensedRing.upperStar Λ f).map inclusion =
      finiteFreeLattice a e ≫ (comapUpperStarIso a f).hom.app L := by
    rw [finiteFreeLatticeUpperStar] at hb
    exact hb
  have hb₀' : b'.hom ≫ (CondensedRing.upperStar Λ g).map inclusion =
      finiteFreeLattice a e' ≫ (comapUpperStarIso a g).hom.app L := by
    rw [finiteFreeLatticeUpperStar] at hb'
    exact hb'
  exact extendScalars_map_eq_of_comp_eq_upperStar_map_finiteFreeLattice a e e'
    (upperStarSquareComparison Λ hP.flip.toCommSq) (upperStarSquareComparison Λ' hP.flip.toCommSq)
    (comapUpperStarIso_comp_upperStarSquareComparison a hP.flip.toCommSq L)
    (finiteFreeTransition hP e e').hom (upperStar_map_hom_comp_finiteFreeTransition hP e e')
    (finiteFreeTransition hP b b').hom
    (upperStar_map_finiteFreeLattice_comp_squareComparison a hP e e' b b' inclusion hb₀ hb₀')

include hb hb' in
set_option maxHeartbeats 1900000 in
/-- Extending scalars in the transition of the specified lattice gives the transition
of its rational bases. -/
theorem extendScalars_map_finiteFreeTransitionOnOverlap :
    (Mod.extendScalars (coefficientMap a P)).map (finiteFreeTransitionOnOverlap hP b b') ≫
        (extendScalarsFiniteFreeIso a P m).hom =
      (extendScalarsFiniteFreeIso a P n).hom ≫ finiteFreeTransitionOnOverlap hP e e' := by
  have h := extendScalars_map_finiteFreeTransition a hP e e' b b' inclusion hb hb'
  have h₁ := pullIso_hom_app_finiteFree_comp a p₁ n
  have h₂ := pullIso_hom_app_finiteFree_comp a p₂ m
  rw [← cancel_epi ((Mod.extendScalars (coefficientMap a P)).map (upperStarFiniteFreeIso Λ p₁ n).hom)]
  simp only [finiteFreeTransitionOnOverlap, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← h₂, reassoc_of% h, ← reassoc_of% h₁]
  simp only [Iso.hom_inv_id_assoc]

end Transition

section Entries

variable {P : Scheme.{u}} {n m : ℕ}
  {α : Mod.finiteFree (condensedRingObj Λ P) n ⟶ Mod.finiteFree (condensedRingObj Λ P) m}
  {β : Mod.finiteFree (condensedRingObj Λ' P) n ⟶ Mod.finiteFree (condensedRingObj Λ' P) m}

set_option maxHeartbeats 1500000 in
/-- Under the canonical identification of an extended finite free module, an entry
of a free module map is extended by the coefficient map on global sections. -/
theorem finFreeEntry_extendScalars
    (h : (Mod.extendScalars (coefficientMap a P)).map α ≫
        (extendScalarsFiniteFreeIso a P m).hom = (extendScalarsFiniteFreeIso a P n).hom ≫ β)
    {i : Fin n} {j : Fin m} {s : Γ (condensedRingObj Λ P)}
    (hs : Mod.finFreeEntry α j i = Mod.regularEndRingHom s) :
    Mod.finFreeEntry β j i = Mod.regularEndRingHom (Γ.map (coefficientMap a P) s) := by
  have h' := congrArg (fun t ↦
    biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ' P)) i ≫
      (extendScalarsFiniteFreeIso a P n).inv ≫ t ≫
        biproduct.π (fun _ : Fin m ↦ Mod.regular (condensedRingObj Λ' P)) j) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ι_comp_extendScalarsFiniteFreeIso_inv_assoc, extendScalarsFiniteFreeIso_hom_comp_π] at h'
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc] at h'
  apply End.ext
  calc (Mod.finFreeEntry β j i).asHom
      = biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ' P)) i ≫ β ≫
          biproduct.π (fun _ : Fin m ↦ Mod.regular (condensedRingObj Λ' P)) j := rfl
    _ = (Mod.extendScalarsObjRegularIso (coefficientMap a P)).inv ≫
          (Mod.extendScalars (coefficientMap a P)).map
            ((biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ P)) i ≫ α) ≫
              biproduct.π (fun _ : Fin m ↦ Mod.regular (condensedRingObj Λ P)) j) ≫
          (Mod.extendScalarsObjRegularIso (coefficientMap a P)).hom := h'.symm
    _ = (Mod.extendScalarsObjRegularIso (coefficientMap a P)).inv ≫
          (Mod.extendScalars (coefficientMap a P)).map (Mod.regularEndRingHom s).asHom ≫
          (Mod.extendScalarsObjRegularIso (coefficientMap a P)).hom :=
        congrArg (fun t ↦ (Mod.extendScalarsObjRegularIso (coefficientMap a P)).inv ≫
            (Mod.extendScalars (coefficientMap a P)).map t ≫
            (Mod.extendScalarsObjRegularIso (coefficientMap a P)).hom)
          ((Category.assoc _ _ _).trans (congrArg End.asHom hs))
    _ = (Mod.regularEndRingHom (Γ.map (coefficientMap a P) s)).asHom ≫
          (Mod.extendScalarsObjRegularIso (coefficientMap a P)).inv ≫
          (Mod.extendScalarsObjRegularIso (coefficientMap a P)).hom :=
        Mod.extendScalarsObjRegularIso_inv_comp_map_assoc _ _ _
    _ = (Mod.regularEndRingHom (Γ.map (coefficientMap a P) s)).asHom := by
        rw [Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 1300000 in
/-- If the coefficient map is monic, a specified lift of an extended entry
determines the original entry. -/
theorem finFreeEntry_of_extendScalars [Mono a]
    (h : (Mod.extendScalars (coefficientMap a P)).map α ≫
        (extendScalarsFiniteFreeIso a P m).hom = (extendScalarsFiniteFreeIso a P n).hom ≫ β)
    {i : Fin n} {j : Fin m} {s : Γ (condensedRingObj Λ P)}
    (hs : Mod.finFreeEntry β j i = Mod.regularEndRingHom (Γ.map (coefficientMap a P) s)) :
    Mod.finFreeEntry α j i = Mod.regularEndRingHom s := by
  obtain ⟨t, ht⟩ := Mod.regularEndRingHom_bijective.surjective (Mod.finFreeEntry α j i)
  have hts := Mod.regularEndRingHom_injective
    ((finFreeEntry_extendScalars a h ht.symm).symm.trans hs)
  have : Mono (coefficientMap a P) := (upperStarFromPoint P).map_mono a
  have hEq : t = s := by
    apply Γ.ext
    apply (cancel_mono (coefficientMap a P)).1
    exact congrArg Γ.hom hts
  exact ht.symm.trans (congrArg Mod.regularEndRingHom hEq)

end Entries

end Langlands.AlgebraicGeometry
