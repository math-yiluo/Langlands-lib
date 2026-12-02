import Langlands.GroupScheme.Torus.SplitTorusPrimePowerTorsionDensity
import Langlands.AbelianScheme.SplitSemiabelianTateRankProof
import Langlands.AbelianScheme.Tate.PrimeToCharacteristicTorsionDensity
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.JacobsonSpace

/-! # Density of prime-power torsion in a split semiabelian group

Let `k` be an algebraically closed field, `ℓ` a prime invertible in `k`, and `G` a commutative
group scheme over `k` which is an extension of an abelian variety `B` by a split torus `T`
(a `SplitSemiabelianPresentation`). The underlying points of the `k`-points of `G` killed by a
power of `ℓ` are dense in `G`.

The proof combines the density of `ℓ`-power torsion in `T` and in `B`. The closure `Z` of the
torsion locus of `G` contains `T`, and is stable under translation by `ℓ`-power torsion points.
Every closed point of `G` over an `ℓ`-power torsion point of `B` is such a translate of a point
of `T`, hence lies in `Z`. If `Z` missed a nonempty open set `W`, the image of `W` in `B` would
be open (the quotient map is smooth), hence would contain an `ℓ`-power torsion point `b`, and
the locally closed set `W ∩ q⁻¹(b)` would contain a closed point of `G`, which lies in `Z`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.SemiabelianPrimePowerTorsion

open GroupScheme GroupScheme.PrimePowerTorsionLocus SplitSemiabelianTateRank

variable {k : Type u} [Field k] [IsAlgClosed k] {G : CommGroupScheme (Spec (CommRingCat.of k))}
  (P : SplitSemiabelianPresentation G) (ℓ : ℕ)

omit [IsAlgClosed k] in
/-- For an abelian scheme, `torsionLocus` agrees by definition with the `ℓ`-power torsion locus
`Tate.PrimePowerTorsion.locus`. -/
theorem torsionLocus_eq_locus (A : AbelianScheme (Spec (CommRingCat.of k))) :
    torsionLocus A.toGrp ℓ = Tate.PrimePowerTorsion.locus A ℓ := rfl

omit [IsAlgClosed k] in
include P in
/-- A commutative group scheme with a split semiabelian presentation is smooth over `k`. -/
theorem smooth_hom : Smooth G.X.hom := by
  have : Smooth (quotientHom P).hom.hom.left := P.smooth
  rw [← Over.w (quotientHom P).hom.hom]
  infer_instance

variable [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
include hℓ

/-- The split torus of the presentation lies in the closure of the `ℓ`-power torsion locus. -/
theorem range_kernelι_subset_closure :
    Set.range (kernelι (quotientHom P)).hom.hom.left ⊆ closure (torsionLocus G.toGrp ℓ) := by
  let e := (Over.forget _).mapIso ((Grp.forget _).mapIso (kernelGrpIso P))
  have hsurj : Function.Surjective (kernelGrpIso P).inv.hom.hom.left := fun x =>
    ⟨e.hom x, by
      change e.inv (e.hom x) = x
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl⟩
  have hK : Dense (torsionLocus (GroupScheme.kernel (quotientHom P)) ℓ) :=
    dense_torsionLocus_of_surjective (kernelGrpIso P).inv hsurj
      (dense_torsionLocus_splitTorus _ ℓ hℓ)
  rintro _ ⟨x, rfl⟩
  apply mapsTo_closure_torsionLocus (kernelι (quotientHom P))
  rw [hK.closure_eq]
  trivial

/-- A closed point of `G` lying over an `ℓ`-power torsion point of the abelian quotient lies in
the closure of the `ℓ`-power torsion locus of `G`. -/
theorem mem_closure_of_isClosed (y : G.X.left) (hy : IsClosed ({y} : Set G.X.left))
    (hq : (quotientHom P).hom.hom.left y ∈ torsionLocus P.quotient.toGrp ℓ) :
    y ∈ closure (torsionLocus G.toGrp ℓ) := by
  obtain ⟨n, t, ht, hty⟩ := hq
  let q := quotientHom P
  let ιq := kernelι q
  have : Smooth G.X.hom := smooth_hom P
  let g : basePoint k ⟶ G.X :=
    Over.homMk (pointOfClosedPoint G.X.hom y hy) (pointOfClosedPoint_comp G.X.hom y hy)
  have hgy : g.left (default : Spec (CommRingCat.of k)) = y := pointOfClosedPoint_apply _ _ _ _
  have hgq : g ≫ q.hom.hom = t := by
    apply Over.OverMorphism.ext
    apply ext_of_apply_closedPoint_eq P.quotient.X.hom
    · rw [Over.comp_left, Category.assoc, Over.w q.hom.hom]
      exact Over.w g
    · exact Over.w t
    · have h1 : g.left (IsLocalRing.closedPoint k) = y := pointOfClosedPoint_apply _ _ _ _
      have h2 : t.left (IsLocalRing.closedPoint k) = t.left (default : Spec (CommRingCat.of k)) :=
        congrArg t.left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
      rw [Over.comp_left, Scheme.Hom.comp_apply]
      exact (congrArg q.hom.hom.left h1).trans (hty.symm.trans h2.symm)
  let φq : (basePoint k ⟶ G.X) →* (basePoint k ⟶ P.quotient.X) :=
    ((yonedaGrp.map q).app (.op (basePoint k))).hom
  let φι : (basePoint k ⟶ (GroupScheme.kernel q).X) →* (basePoint k ⟶ G.X) :=
    ((yonedaGrp.map ιq).app (.op (basePoint k))).hom
  have hφq : ∀ x, φq x = x ≫ q.hom.hom := fun _ => rfl
  have hφι : ∀ x, φι x = x ≫ ιq.hom.hom := fun _ => rfl
  have hN : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  have hgN : φq (g ^ (ℓ ^ n)) = 1 := by rw [_root_.map_pow, hφq, hgq, ht]
  let t' : basePoint k ⟶ (GroupScheme.kernel q).X :=
    (kernelPointsEquiv q (basePoint k)).symm ⟨_, hgN⟩
  have ht' : φι t' = g ^ (ℓ ^ n) :=
    congrArg Subtype.val ((kernelPointsEquiv q (basePoint k)).apply_symm_apply ⟨_, hgN⟩)
  obtain ⟨s, hs⟩ := kernel_pow_surjective P hN t'
  let g' := g * (φι s)⁻¹
  have hg'N : g' ^ (ℓ ^ n) = 1 := by
    rw [mul_pow, inv_pow, ← _root_.map_pow, hs, ht', mul_inv_cancel]
  have hg : φι s * g' = g := by
    change φι s * (g * (φι s)⁻¹) = g
    rw [mul_comm g, mul_inv_cancel_left]
  have hmem : (φι s).left (default : Spec (CommRingCat.of k)) ∈
      closure (torsionLocus G.toGrp ℓ) := by
    apply range_kernelι_subset_closure P ℓ hℓ
    refine ⟨s.left (default : Spec (CommRingCat.of k)), ?_⟩
    rw [hφι, Over.comp_left, Scheme.Hom.comp_apply]
  have h := mulRight_mapsTo_closure (G := G.toGrp) g' n hg'N hmem
  rw [mulRight_apply, hg, hgy] at h
  exact h

include P in
/-- **Prime-power torsion is dense in a split semiabelian group.** Let `k` be algebraically
closed and `ℓ` a prime invertible in `k`. For a commutative group scheme `G` over `k` which is
an extension of an abelian variety by a split torus, the underlying points of the `k`-points of
`G` killed by a power of `ℓ` are dense in `G`. -/
theorem dense_torsionLocus : Dense (torsionLocus G.toGrp ℓ) := by
  let q := quotientHom P
  have : Smooth q.hom.hom.left := P.smooth
  have : Smooth G.X.hom := smooth_hom P
  have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
  rw [dense_iff_closure_eq]
  by_contra hne
  set Z := closure (torsionLocus G.toGrp ℓ) with hZ
  have hW : (Zᶜ).Nonempty := Set.nonempty_compl.mpr hne
  have hWo : IsOpen Zᶜ := isClosed_closure.isOpen_compl
  have hqW : IsOpen (q.hom.hom.left '' Zᶜ) := q.hom.hom.left.isOpenMap _ hWo
  have hB : Dense (torsionLocus P.quotient.toGrp ℓ) := by
    rw [torsionLocus_eq_locus]
    exact Tate.PrimePowerTorsion.dense_locus_of_ne_zero P.quotient ℓ hℓ
  obtain ⟨b, ⟨y₁, hy₁W, hy₁b⟩, hbT⟩ := hB.inter_open_nonempty _ hqW (hW.image _)
  obtain ⟨n, t, ht, htb⟩ := hbT
  have hb : IsClosed ({b} : Set P.quotient.X.left) := by
    have h := ((pointEquivClosedPoint P.quotient.X.hom) ⟨t.left, Over.w t⟩).2
    have h2 : t.left (IsLocalRing.closedPoint k) = b :=
      (congrArg t.left (Subsingleton.elim (α := PrimeSpectrum k) _ _)).trans htb
    rw [← h2]
    exact h
  let F : Set G.X.left := Zᶜ ∩ q.hom.hom.left ⁻¹' {b}
  have hF : F.Nonempty := ⟨y₁, hy₁W, hy₁b⟩
  have hFlc : IsLocallyClosed F :=
    hWo.isLocallyClosed.inter (hb.preimage q.hom.hom.left.continuous).isLocallyClosed
  obtain ⟨y, ⟨hyW, hyb⟩, hyc⟩ := nonempty_inter_closedPoints hF hFlc
  apply hyW
  apply mem_closure_of_isClosed P ℓ hℓ y hyc
  refine ⟨n, t, ht, ?_⟩
  rw [htb]
  exact hyb.symm

end Langlands.AbelianScheme.SemiabelianPrimePowerTorsion
