import Langlands.GroupScheme.QuasiSplitPiRank
import Langlands.GroupScheme.KottwitzCoverAlignment
import Langlands.GroupScheme.KottwitzKillingWeil
import Langlands.GroupScheme.WeilMatrixNormOneRank
import Langlands.GroupScheme.LocalAnisotropicLie
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Killing form comparisons on simply connected covers -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme
open GaloisCocycle KottwitzHilbert CentralSimple CentralSimpleUnits
open scoped Lie.FieldLie

namespace KottwitzCoverComparison
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {G H A B C D : GroupScheme (Spec (CommRingCat.of k))}

/-- Rationally identify the two quasi-split models. Transport the residual
conjugation into the ambient group to retain the entire matching square. -/
private theorem align_ambient [CharZero k] [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
    (f : A ⟶ G) (g : B ⟶ H) (s : D ≅ B)
    (φ : LocalGroupIso G H (cover k Ω)) (ψ : LocalGroupIso A B (cover k Ω))
    (e : LocalGroupIso D C (cover k Ω)) (hA : IsQuasiSplit A) (hC : IsQuasiSplit C)
    (hψ : Inner ψ) (he : Inner e)
    (hm : ∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ A.X),
      ψ.toFun a x ≫ g.hom.hom = φ.toFun a (x ≫ f.hom.hom)) :
    ∃ (l : C ≅ A) (Φ : LocalGroupIso H G (cover k Ω)),
      ∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ D.X),
        e.toFun a x ≫ (l.hom ≫ f).hom.hom = Φ.toFun a (x ≫ (s.hom ≫ g).hom.hom) := by
  let θ := e.symm.trans ((LocalGroupIso.ofIso s (cover k Ω)).trans ψ.symm)
  have hθ : Inner θ := he.symm.trans ((Inner.ofIso s).trans hψ.symm)
  obtain ⟨l, c, hl⟩ := geometric_alignment hC hA θ hθ
  let d := θ.toFun (𝟙 _) c
  let u := (LocalGroupIso.ofIso (Iso.refl G) (cover k Ω)).twist
    (AutomorphicAction.conjugation f) d
  refine ⟨l, φ.symm.trans u, fun a x => ?_⟩
  have hd : θ.toFun a (a ≫ c) = a ≫ d := by
    simpa only [Category.comp_id] using θ.naturality a (𝟙 _) c
  have ht : θ.toFun a (e.toFun a x) ≫ f.hom.hom =
      φ.symm.toFun a (x ≫ (s.hom ≫ g).hom.hom) := by
    change (ψ.toFun a).symm (((e.toFun a).symm (e.toFun a x)) ≫ s.hom.hom.hom) ≫ f.hom.hom =
      (φ.toFun a).symm _
    apply (φ.toFun a).injective
    rw [MulEquiv.symm_apply_apply, ← hm, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, Category.assoc, Grp.comp_hom_hom]
  rw [Grp.comp_hom_hom, ← Category.assoc]
  change (e.toFun a x ≫ l.hom.hom.hom) ≫ f.hom.hom =
    (AutomorphicAction.conjugation f).act (a ≫ d)
      (φ.symm.toFun a (x ≫ (s.hom ≫ g).hom.hom)) ≫ 𝟙 G.X
  rw [hl, map_mul, map_mul, map_inv, hd, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, ht, AutomorphicAction.conjugation_act, Category.comp_id]

/-- The projection onto a factor retracts the factor inclusion before applying
an ambient map with injective differential. -/
private theorem injective_factor [IsAffineHom A.X.hom] [IsAffineHom G.X.hom]
    (f : A ⟶ G) (hf : Function.Injective (Lie.targetMapLinear f k))
    {I : Type u} [Finite I] (C : I → GroupScheme (Spec (CommRingCat.of k)))
    [∀ i, IsAffineHom (C i).X.hom] (l : pi C ≅ A) (i : I) :
    Function.Injective (Lie.targetMapLinear (piFactorInclusionHom C i ≫ l.hom ≫ f) k) := by
  let j := piFactorInclusionHom C i ≫ l.hom
  let r := l.inv ≫ Pi.π C i
  have hj : j ≫ r = 𝟙 _ := by simp [j, r]
  intro x y h
  have hxy : Lie.targetMapLinear j k x = Lie.targetMapLinear j k y := by
    apply hf
    apply Additive.toMul.injective
    apply Subtype.ext
    change (x.toMul.val ≫ j.hom.hom) ≫ f.hom.hom = (y.toMul.val ≫ j.hom.hom) ≫ f.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
      show j ≫ f = piFactorInclusionHom C i ≫ l.hom ≫ f from Category.assoc _ _ _]
    exact congrArg (fun z => z.toMul.val) h
  apply Additive.toMul.injective
  apply Subtype.ext
  have eq := congrArg (fun z => z.toMul.val ≫ r.hom.hom) hxy
  change (x.toMul.val ≫ j.hom.hom) ≫ r.hom.hom = (y.toMul.val ≫ j.hom.hom) ≫ r.hom.hom at eq
  simpa only [Category.assoc, ← Grp.comp_hom_hom, hj, Grp.id_hom_hom, Category.comp_id] using eq

/-- One factor paired with its quasi-split model, with a comparison that works
for every matching pair of ambient homomorphisms. -/
private theorem factor (k Ω : Type u) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (P : GroupScheme (Spec (CommRingCat.of k))) (hp : IsSimplyConnected P)
    (hs : IsAlmostSimple P) (ha : IsAnisotropic P) :
    ∃ (C D : GroupScheme (Spec (CommRingCat.of k)))
      (_ : IsAffineHom C.X.hom) (_ : IsAffineHom D.X.hom)
      (_ : D ≅ P) (r : ℕ) (e : LocalGroupIso D C (cover k Ω)),
      IsQuasiSplit C ∧ splitRank C = ↑r ∧ Inner e ∧
      ∀ {G H : GroupScheme (Spec (CommRingCat.of k))}
        [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
        [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
        (i : C ⟶ G) (j : D ⟶ H) (Φ : LocalGroupIso H G (cover k Ω)),
        Function.Injective (Lie.targetMapLinear i k) →
        (∀ {U : Over (Spec (CommRingCat.of k))} (a : U ⟶ cover k Ω) (x : U ⟶ D.X),
          e.toFun a x ≫ i.hom.hom = Φ.toFun a (x ≫ j.hom.hom)) →
        TraceDecomposition r
          (fun x => killingForm k (Additive (lieKernel G k))
            (Lie.targetMapLinear i k x) (Lie.targetMapLinear i k x))
          (fun x => killingForm k (Additive (lieKernel H k))
            (Lie.targetMapLinear j k x) (Lie.targetMapLinear j k x)) := by
  let : IsAffineHom P.X.hom := hp.isSemisimple.isConnectedReductive.isAffineHom
  obtain ⟨E, _, _, _, _, D, _, _, _, _, _, _, i, -⟩ := localAnisotropicLie k P hp hs ha
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let n := reducedDegree E D
  obtain ⟨hq, hr⟩ := weilMatrixNormOneRank k E n
  obtain ⟨e, he, ht⟩ := kottwitzKillingWeil (k := k) (E := E) (D := D) (Ω := Ω) (n := n) rfl
  exact ⟨_, _, isAffineHom_of_isAffine _, isAffineHom_of_isAffine _, i.symm, n - 1, e, hq, hr, he, ht⟩

end KottwitzCoverComparison
open KottwitzCoverComparison

set_option maxHeartbeats 1000000 in
/-- Pair the almost-simple factors of the anisotropic cover with their
quasi-split models and align the ambient comparisons simultaneously. -/
theorem kottwitzKillingCovers : KottwitzKillingCoversStatement.{u} := by
  intro k _ _ _ _ _ L _ _ _ _ G H A B _ _ _ _ f g hG hH _ hB hA ha hf _ φ ψ hm hψ
  let Ω := AlgebraicClosure k
  let v : L →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra L Ω := v.toAlgebra
  let : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun x => (v.commutes x).symm
  obtain ⟨P⟩ := hB.nonempty_almostSimpleProduct
  let := Fintype.ofFinite P.Index
  have hani (t : P.Index) : IsAnisotropic (P.factor t) := by
    apply isAnisotropic_iff.mpr
    intro I _ i hi
    exact isAnisotropic_iff.mp ha I (i ≫ P.inclusion t) (hi.comp (P.isClosedSubgroup_inclusion t))
  choose C D hC hD s r e h using fun t =>
    factor k Ω (P.factor t) (P.isSimplyConnected t) (P.isAlmostSimple t) (hani t)
  let S := Pi.mapIso s ≪≫ P.iso.symm
  obtain ⟨hq, hr⟩ := quasiSplitPiRank C (fun i => (h i).1)
  have hin : Inner ψ := hψ
  let p := coverMap k L Ω
  obtain ⟨l, Φ, hΦ⟩ := align_ambient f g S (φ.refine p) (ψ.refine p) (product e) hA hq
    hin.refine (inner_product e (fun i => (h i).2.2.1)) (fun a x => hm (a ≫ p) x)
  refine ⟨P.Index, inferInstance, C, D, hC, hD, l, S, r, ?_, ?_⟩
  · rw [← splitRank_eq_of_iso l, hr, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).2.1)
  intro t
  let : Smooth G.X.hom := hG.smooth
  let : Smooth H.X.hom := hH.smooth
  apply (h t).2.2.2 (piFactorInclusionHom C t ≫ l.hom ≫ f)
    (piFactorInclusionHom D t ≫ S.hom ≫ g) Φ (injective_factor f hf C l t)
  intro U a x
  have hmatch := hΦ a (x ≫ (piFactorInclusionHom D t).hom.hom)
  rw [product_inclusion] at hmatch
  simpa only [Grp.comp_hom_hom, Category.assoc] using hmatch

end Langlands.GroupScheme
