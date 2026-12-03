import Langlands.Geometry.Building.RootDepthTorusRestriction
import Langlands.Geometry.Building.SplitRootLineValue
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Scaling an ordered product of split root points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "R" => CommRingCat.of k
local notation "Ga" => VectorGroup.groupScheme R 1

/-- The point with field coordinate `c` on a supplied additive line. -/
def splitRootLinePoint (x : Ga ⟶ G) (c : k) : rationalPoints G :=
  gaRationalEquiv k (Multiplicative.ofAdd c) ≫ x.hom.hom

private theorem splitRootLinePoint_pullback {K : Type u} [Field K] [Algebra k K]
    (x : Ga ⟶ G) (c : k) :
    let π := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let q : Over.mk π ⟶ Over.mk (𝟙 (Spec R)) := Over.homMk π (Category.comp_id _)
    q ≫ splitRootLinePoint x c = VectorGroup.scalarPoint R (Over.mk π)
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (algebraMap k K c)) ≫ x.hom.hom := by
  dsimp only
  unfold splitRootLinePoint
  rw [ChevalleyRootFamily.gaRationalEquiv_eq_scalarPoint, ← Category.assoc,
    VectorGroup.scalarPoint_comp]
  let π := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let q : Over.mk π ⟶ Over.mk (𝟙 (Spec R)) := Over.homMk π (Category.comp_id _)
  have hleft : q.left = Spec.map (CommRingCat.ofHom (algebraMap k K)) := rfl
  change VectorGroup.scalarPoint R (Over.mk π) (q.left.appTop ((Scheme.ΓSpecIso R).inv c)) ≫
    x.hom.hom = _
  rw [hleft, show (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop
        ((Scheme.ΓSpecIso R).inv c) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (algebraMap k K c) from
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))) c).symm]

private theorem charValue_on_cocharacter (χ : characterLattice S) (ν : cocharacterLattice S)
    (Z : Over (Spec R)) (p : Z ⟶ (Gm (Spec R)).X) :
    VectorGroup.charValue χ Z (p ≫ (CommGroupScheme.groupHom ν).hom.hom) =
      ((Gm.pointsEquiv _ Z p ^ latticePairing S χ ν : (Γ(Z.left, ⊤))ˣ) : Γ(Z.left, ⊤)) := by
  unfold VectorGroup.charValue
  rw [← comp_groupHom_comp, latticePairing_apply]
  conv_lhs => rw [← (gmEndEquiv k).symm_apply_apply (ν ≫ χ), gmEndEquiv_symm_comp, map_zpow]

/-- A factor on a line of restricted weight `m • a` scales by the `m`th power of the
ratio of the two nonzero source coordinates. -/
theorem splitRootLinePoint_orderedProduct_scale
    {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ H}
    (f : G ⟶ H) (τ : S ⟶ T) (hf : i ≫ f = CommGroupScheme.groupHom τ ≫ j)
    {a : characterLattice S} {x : Ga ⟶ G} (hx : VectorGroup.IsTorusEquivariant i x a)
    (ν : cocharacterLattice S) (hν : latticePairing S a ν = 2)
    {n : ℕ} (b : Fin n → characterLattice T) (m : Fin n → ℕ)
    (hm : ∀ l, τ ≫ b l = m l • a)
    (y : Fin n → (Ga ⟶ H)) (hy : ∀ l, VectorGroup.IsTorusEquivariant j (y l) (b l))
    (c : Fin n → k) (t₀ t : kˣ)
    (heq : (List.ofFn fun l => splitRootLinePoint (y l) (c l)).prod =
      rationalPoints.map f (splitRootLinePoint x (t₀ : k))) :
    (List.ofFn fun l => splitRootLinePoint (y l) (((t / t₀ : kˣ) : k) ^ m l * c l)).prod =
      rationalPoints.map f (splitRootLinePoint x (t : k)) := by
  let K := AlgebraicClosure k
  let ρ := CommRingCat.ofHom (algebraMap k K)
  let π := Spec.map ρ
  let Z : Over (Spec R) := Over.mk π
  let q : Z ⟶ Over.mk (𝟙 (Spec R)) := Over.homMk π (Category.comp_id _)
  let toSections : k →+* Γ(Z.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).comp (algebraMap k K)
  have hpull {J : GroupScheme (Spec R)} (z : Ga ⟶ J) (d : k) :
      q ≫ splitRootLinePoint z d =
        VectorGroup.scalarPoint R Z (toSections d) ≫ z.hom.hom := by
    exact splitRootLinePoint_pullback (K := K) z d
  let r : kˣ := t / t₀
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K (r : k)) zero_lt_two
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd
    exact ((map_ne_zero (algebraMap k K)).2 (Units.ne_zero r)) hd.symm
  let e : (Γ(Z.left, ⊤))ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom (Units.mk0 d hd0)
  have he : (e : Γ(Z.left, ⊤)) ^ 2 = toSections (r : k) := by
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv d ^ 2 = _
    rw [← map_pow, hd]
    rfl
  let p : Z ⟶ (Gm (Spec R)).X := (Gm.pointsEquiv _ Z).symm e
  let s : Z ⟶ S.X := p ≫ (CommGroupScheme.groupHom ν).hom.hom
  let s' : Z ⟶ T.X := s ≫ (CommGroupScheme.groupHom τ).hom.hom
  let h : Z ⟶ H.X := s' ≫ j.hom.hom
  have hp : Gm.pointsEquiv _ Z p = e := (Gm.pointsEquiv _ Z).apply_symm_apply e
  have hχ : VectorGroup.charValue a Z s = toSections (r : k) := by
    dsimp only [s]
    rw [charValue_on_cocharacter, hν, hp]
    simpa only [zpow_ofNat, Units.val_pow_eq_pow_val] using he
  have hχ' (l : Fin n) : VectorGroup.charValue (b l) Z s' =
      toSections (r : k) ^ m l := by
    have hpair := latticePairing_comp_torusHom_of_restrict_eq_nsmul τ a ν (hm l)
    have hs' : s' = p ≫ (CommGroupScheme.groupHom (ν ≫ τ)).hom.hom := by
      exact (comp_groupHom_comp p ν τ).symm
    rw [hs', charValue_on_cocharacter, hpair, hν, nsmul_eq_mul,
      Int.mul_comm, zpow_mul, hp, zpow_ofNat, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, he]
  have hh : (s ≫ i.hom.hom) ≫ f.hom.hom = h := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hf, Grp.comp_hom_hom, ← Category.assoc]
  let baseChange : rationalPoints H →* (Z ⟶ H.X) := precompHom q H
  let conj : (Z ⟶ H.X) →* (Z ⟶ H.X) := (MulAut.conj h).toMonoidHom
  have hsource : conj (baseChange (rationalPoints.map f (splitRootLinePoint x (t₀ : k)))) =
      baseChange (rationalPoints.map f (splitRootLinePoint x (t : k))) := by
    have heq' := congrArg (· ≫ f.hom.hom) (hx Z s (toSections (t₀ : k)))
    simp only [MonObj.mul_comp, GrpObj.inv_comp, hh, Category.assoc] at heq'
    have hmul : toSections (r : k) * toSections (t₀ : k) = toSections (t : k) := by
      rw [← map_mul, ← Units.val_mul, show r * t₀ = t by simp [r]]
    rw [hχ, hmul] at heq'
    change h * (q ≫ splitRootLinePoint x (t₀ : k) ≫ f.hom.hom) * h⁻¹ =
      q ≫ splitRootLinePoint x (t : k) ≫ f.hom.hom
    rw [← Category.assoc q, hpull, Category.assoc, ← Category.assoc q, hpull, Category.assoc]
    exact heq'
  have htarget (l : Fin n) : conj (baseChange (splitRootLinePoint (y l) (c l))) =
      baseChange (splitRootLinePoint (y l) ((r : k) ^ m l * c l)) := by
    change h * (q ≫ splitRootLinePoint (y l) (c l)) * h⁻¹ =
      q ≫ splitRootLinePoint (y l) ((r : k) ^ m l * c l)
    rw [hpull, hpull, map_mul, map_pow, ← hχ']
    exact hy l Z s' (toSections (c l))
  have hπ : Epi π := by
    obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff ρ).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat k K))
    exact Flat.epi_of_flat_of_surjective _
  apply Over.OverMorphism.ext
  apply (cancel_epi π).mp
  change (baseChange (List.ofFn fun l => splitRootLinePoint (y l) ((r : k) ^ m l * c l)).prod).left =
    (baseChange (rationalPoints.map f (splitRootLinePoint x (t : k)))).left
  apply congrArg CommaMorphism.left
  rw [← hsource, ← heq]
  simp only [map_list_prod, List.map_ofFn]
  exact congrArg (fun points : Fin n → (Z ⟶ H.X) => (List.ofFn points).prod)
    (funext fun l => (htarget l).symm)

end Langlands.Geometry.Building
