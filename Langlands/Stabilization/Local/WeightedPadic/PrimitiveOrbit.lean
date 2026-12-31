import Langlands.Endoscopy.MW.LeviCentralizerProof
import Langlands.Endoscopy.MW.LeviWeylProof

/-! # Finite orbits on central cocharacters of a Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.GroupScheme.SubgroupFunctor
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "𝕊" => Spec (CommRingCat.of F)
local notation "bF" => toAlgebraicClosure F
local notation "BC" => GroupScheme.baseChange bF

set_option backward.isDefEq.respectTransparency false

private theorem normalizes {M : GroupScheme 𝕊} (m : M ⟶ G) {β : M ≅ M} {δ : G ≅ G}
    (h : β.hom ≫ m = m ≫ δ.hom) {t : rationalPoints ((BC).obj G)}
    (ht : (BC).mapIso δ = ((BC).obj G).innerIso t) :
    t ∈ ((range m).normalizer.baseChange bF).carrier (Over.mk (𝟙 _)) := by
  rw [normalizer_baseChange, ← range_baseChangeHom]
  apply mem_normalizer_range_of_innerIso ((BC).mapIso β)
  rw [← ht, Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp,
    ← Functor.map_comp, h]

private theorem fixesCentral (A : MW.ParabolicPair G) {β : A.M ≅ A.M} {δ : G ≅ G}
    (h : β.hom ≫ A.m = A.m ≫ δ.hom) (hp : range (A.i ≫ δ.hom) = range A.i)
    {t : rationalPoints ((BC).obj G)} (ht : (BC).mapIso δ = ((BC).obj G).innerIso t)
    {C : GroupScheme 𝕊} {χ : C ⟶ A.M} (hχ : IsCentral χ) : χ ≫ β.hom = χ := by
  have := A.mono_i
  have : IsIso δ.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso δ).hom)
  have hi : (range A.i).IsRepresentedBy A.i := ⟨inferInstance, rfl⟩
  have hj : (range A.i).IsRepresentedBy (A.i ≫ δ.hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, hp⟩
  have htM : t ∈ (range ((BC).map A.m)).carrier (Over.mk (𝟙 _)) := by
    rw [range_baseChangeHom, mem_baseChange, ← A.joint_iff]
    exact ⟨normalizes A.i (β := hj.isoOfIsRepresentedBy hi)
      (hj.isoOfIsRepresentedBy_hom_comp hi) ht, normalizes A.m h ht⟩
  obtain ⟨m, hm⟩ := mem_range.mp htM
  have hrep : (range A.m).IsRepresentedBy A.m := ⟨A.mono_m, rfl⟩
  have := (hrep.baseChange bF).1
  have hb : (BC).map β.hom = (((BC).obj A.M).innerIso m).hom := by
    apply Grp.hom_ext
    apply (cancel_mono ((BC).map A.m).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, ← Functor.map_comp, h, Functor.map_comp,
      innerIso_hom_comp, hm, ← ht, Functor.mapIso_hom]
  apply (BC).map_injective
  rw [Functor.map_comp, hb, (hχ.baseChange bF).comp_innerIso_hom]

private theorem sameImage (A : MW.ParabolicPair G) {C : GroupScheme 𝕊}
    {χ : C ⟶ A.M} (hχ : IsCentral χ) {e : (BC).obj G ≅ (BC).obj G}
    {δ δ' : G ≅ G} {β β' : A.M ≅ A.M}
    (h : β.hom ≫ A.m = A.m ≫ δ.hom) (h' : β'.hom ≫ A.m = A.m ≫ δ'.hom)
    {s t : rationalPoints ((BC).obj G)}
    (hs : (BC).map δ.hom = (((BC).obj G).innerIso s).hom ≫ e.hom)
    (ht : (BC).map δ'.hom = (((BC).obj G).innerIso t).hom ≫ e.hom)
    (hp : range (A.i ≫ δ.hom) = range (A.i ≫ δ'.hom)) : χ ≫ β.hom = χ ≫ β'.hom := by
  have hh : (β ≪≫ β'.symm).hom ≫ A.m = A.m ≫ (δ ≪≫ δ'.symm).hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
      LeviCentralizerProof.inv_square h', ← Category.assoc, h, Category.assoc]
  have he : range (A.i ≫ (δ ≪≫ δ'.symm).hom) = range A.i := by
    apply (range_comp_iso_eq_iff _ _ δ').mp
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, hp]
  have ht' : (BC).mapIso (δ ≪≫ δ'.symm) = ((BC).obj G).innerIso (t⁻¹ * s) := by
    apply Iso.ext
    rw [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, Iso.symm_hom,
      ← cancel_mono ((BC).mapIso δ').hom, Functor.mapIso_hom, Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id, (BC).map_id, Category.comp_id,
      hs, ht, innerIso_mul_hom, innerIso_inv_hom, Category.assoc, Iso.inv_hom_id_assoc]
  have hf := fixesCentral A hh he ht' hχ
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc] at hf
  exact (Iso.comp_inv_eq _).mp hf

private def layer (A : MW.ParabolicPair G) {C : GroupScheme 𝕊} (χ : C ⟶ A.M)
    (e : (BC).obj G ≅ (BC).obj G) : Set (C ⟶ A.M) :=
  {ν | ∃ (δ : G ≅ G) (β : A.M ≅ A.M) (s : rationalPoints ((BC).obj G)),
    ν = χ ≫ β.hom ∧ β.hom ≫ A.m = A.m ≫ δ.hom ∧
      (BC).map δ.hom = (((BC).obj G).innerIso s).hom ≫ e.hom}

private theorem finite_layer (A : MW.ParabolicPair G) {C : GroupScheme 𝕊}
    {χ : C ⟶ A.M} (hχ : IsCentral χ) (e : (BC).obj G ≅ (BC).obj G) :
    (layer A χ e).Finite := by
  classical
  obtain ⟨n, hn⟩ := leviParabolicFinite F G A.reductive A.P A.M A.i A.l A.parabolic A.levi
  by_contra hi
  let f : Fin (n + 1) ↪ layer A χ e := Fin.valEmbedding.trans (Set.Infinite.natEmbedding _ hi)
  choose d b s hv hm hs using (fun j => show ∃ (δ : G ≅ G) (β : A.M ≅ A.M)
    (s : rationalPoints ((BC).obj G)), (f j).val = χ ≫ β.hom ∧ β.hom ≫ A.m = A.m ≫ δ.hom ∧
      (BC).map δ.hom = (((BC).obj G).innerIso s).hom ≫ e.hom from (f j).property)
  apply Nat.not_succ_le_self n
  refine hn (n + 1) (fun _ => A.P) (fun j => A.i ≫ (d j).hom)
    (fun j => (b j).inv ≫ A.l) (fun j => A.parabolic.comp_iso _)
    (fun j => A.levi.iso_comp (b j).symm) ?_ ?_
  · intro j
    rw [Category.assoc, ← Category.assoc A.l, ← show (b j).hom ≫ A.m = _ from hm j,
      Iso.inv_hom_id_assoc]
  intro i j hij
  apply f.injective
  exact Subtype.ext ((hv i).trans ((sameImage A hχ (hm i) (hm j) (hs i) (hs j) hij).trans
    (hv j).symm))

private theorem right_inner (e : G ≅ G) (s t : rationalPoints G) :
    ∃ u : rationalPoints G, (G.innerIso s).hom ≫ e.hom ≫ (G.innerIso t).hom =
      (G.innerIso u).hom ≫ e.hom := by
  obtain ⟨a,ha⟩ := (rationalPoints.mapEquiv e).surjective t
  change a ≫ e.hom.hom.hom = t at ha
  refine ⟨a * s, ?_⟩
  rw [innerIso_mul_hom, Category.assoc, innerIso_hom_comp e.hom a, ha]

/-- An automorphism induced by ordinary or twisted conjugation on the Levi. -/
def Transport (A : MW.ParabolicPair G) (θ : G ≅ G) (β : A.M ≅ A.M) : Prop :=
  ∃ g : rationalPoints G, β.hom ≫ A.m = A.m ≫ (G.innerIso g).hom ∨
    β.hom ≫ A.m = A.m ≫ (adjointAt θ g).hom

set_option maxHeartbeats 800000 in
/-- Every central map has a finite invariant set containing it, even when the
ambient twist has only finite geometric outer order. -/
theorem finiteTransport (A : MW.ParabolicPair G) {θ : G ≅ G} (hθ : FiniteGeometricOuterOrder θ)
    {C : GroupScheme 𝕊} {χ : C ⟶ A.M} (hχ : IsCentral χ) :
    ∃ S : Set (C ⟶ A.M), S.Finite ∧ χ ∈ S ∧ (∀ ν ∈ S, IsCentral ν) ∧
      ∀ β : A.M ≅ A.M, Transport A θ β → ∀ ν ∈ S, ν ≫ β.hom ∈ S := by
  obtain ⟨N, hN, t, ht⟩ := hθ
  let e : ℕ → ((BC).obj G ≅ (BC).obj G) := fun r =>
    (fun f => f ≪≫ (BC).mapIso θ)^[r] (Iso.refl _)
  change e N = ((BC).obj G).innerIso t at ht
  have es (r : ℕ) : e (r+1) = e r ≪≫ (BC).mapIso θ := Function.iterate_succ_apply' _ _ _
  refine ⟨⋃ r ∈ Set.Iio N, layer A χ (e r),
    (Set.finite_Iio N).biUnion (fun r _ => finite_layer A hχ (e r)), ?_, ?_, ?_⟩
  · refine Set.mem_iUnion₂.mpr ⟨0, hN, Iso.refl _, Iso.refl _, 1, ?_, ?_, ?_⟩
    · simp
    · simp
    · change (BC).map (𝟙 G) = _ ≫ 𝟙 _
      rw [(BC).map_id, innerIso_one_hom, Category.comp_id]
  · intro ν hν
    obtain ⟨r, _, δ, β, s, rfl, -, -⟩ := Set.mem_iUnion₂.mp hν
    exact hχ.comp_iso β
  rintro β ⟨g, hg⟩ ν hν
  obtain ⟨r, hr, d, b, s, rfl, hm, hs⟩ := Set.mem_iUnion₂.mp hν
  change r < N at hr
  let u := baseChangeBasePoint bF G g
  rcases hg with hg | hg
  · obtain ⟨a,ha⟩ := right_inner (e r) s u
    refine Set.mem_iUnion₂.mpr ⟨r, hr, d ≪≫ G.innerIso g, b ≪≫ β, a,
      Category.assoc _ _ _, ?_, ?_⟩
    · rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hg, ← Category.assoc, hm, Category.assoc]
    rw [Iso.trans_hom, Functor.map_comp, hs, baseChange_innerIso_hom, Category.assoc]
    exact ha
  have hd : (b ≪≫ β).hom ≫ A.m = A.m ≫ (d ≪≫ adjointAt θ g).hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, hg, ← Category.assoc, hm, Category.assoc]
  obtain ⟨a,ha⟩ := right_inner (e (r+1)) s u
  have H : (BC).map (d ≪≫ adjointAt θ g).hom = (((BC).obj G).innerIso a).hom ≫ (e (r+1)).hom := by
    rw [← ha, es, adjointAt, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Functor.map_comp, Functor.map_comp, hs, baseChange_innerIso_hom, Functor.mapIso_hom]
    simp only [Category.assoc, u]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr' | hr'
  · exact Set.mem_iUnion₂.mpr ⟨r+1, hr', d ≪≫ adjointAt θ g, b ≪≫ β, a, Category.assoc _ _ _, hd, H⟩
  refine Set.mem_iUnion₂.mpr ⟨0, hN, d ≪≫ adjointAt θ g, b ≪≫ β, t * a, Category.assoc _ _ _, hd, ?_⟩
  rw [H, show r + 1 = N from hr', ht, innerIso_mul_hom]
  exact (Category.comp_id _).symm

end Langlands.Stabilization.Local.WeightedPadic.Generation
