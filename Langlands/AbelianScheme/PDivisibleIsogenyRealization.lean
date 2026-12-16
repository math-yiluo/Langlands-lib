import Langlands.AbelianScheme.PDivisibleIsogenyRealizationStatement
import Langlands.AbelianScheme.FiniteFlatSubgroupQuotient
import Langlands.AbelianScheme.IsogenyFactorization
import Langlands.Geometry.FormalGroup.PDivisibleLevelDivision
import Langlands.Geometry.FormalGroup.PDivisibleRationalInjectivity
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Realization of integral isogenies of abelian torsion towers -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.AbelianScheme

open GroupScheme HomogeneousCosetRelation

namespace TowerRealization

section Geometry

variable {k : Type u} [Field k]
local notation "K" => Spec (CommRingCat.of k)

/-- A finite homomorphism killing the subgroup is constant on its cosets.
The preimage of an affine neighborhood of the common image is affine. -/
private theorem affine_cosets {G N : GroupScheme K} (i : N ⟶ G) (a : G ⟶ G)
    (ha : IsFinite a.hom.hom.left) (hi : i.hom.hom ≫ a.hom.hom = 1)
    (x : G.X.left) : ∃ U : G.X.left.Opens, IsAffineOpen U ∧
      ∀ r : (arrows i).left, (source i).left r = x → (target i).left r ∈ U := by
  have h : target i ≫ a.hom.hom = source i ≫ a.hom.hom := by
    unfold target source
    rw [MonObj.mul_comp, Category.assoc, hi, MonObj.comp_one, mul_one]
  have h' : (target i).left ≫ a.hom.hom.left = (source i).left ≫ a.hom.hom.left :=
    congrArg (fun b => b.left) h
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := a.hom.hom.left x) (U := ⊤) trivial
  refine ⟨a.hom.hom.left ⁻¹ᵁ V, hV.preimage _, fun r hr => ?_⟩
  change a.hom.hom.left ((target i).left r) ∈ V
  rwa [← Scheme.Hom.comp_apply, h', Scheme.Hom.comp_apply, hr]

/-- Descend multiplication through a quotient by a finite subgroup of its kernel. -/
private theorem quotient (A : AbelianScheme K) {N : GroupScheme K}
    (i : N ⟶ A.toGrp) [Mono i.hom.hom] [IsFinite N.X.hom] (m : ℕ) (hm : m ≠ 0)
    (hi : i.hom.hom ≫ (GroupScheme.multiplication A.toGrp (m : ℤ)).hom.hom = 1) :
    ∃ (B : AbelianScheme K) (q : A ⟶ B) (s : B ⟶ A),
      IsIsogeny q ∧ q ≫ s = m • 𝟙 A ∧ s ≫ q = m • 𝟙 B ∧
      SubgroupFunctor.range (GroupScheme.kernelι (groupHom q)) = SubgroupFunctor.range i := by
  let a := GroupScheme.multiplication A.toGrp (m : ℤ)
  have ha : GroupScheme.IsIsogeny a := GroupScheme.multiplicationIsogeny _ A.toGrp
    inferInstance inferInstance inferInstance _ (Nat.cast_ne_zero.mpr hm)
  obtain ⟨B, q, hfin, hf, _⟩ := exists_abelian_quotient_of_finite_subgroup A i
    (affine_cosets i a ha.1 hi)
  have hq : GroupScheme.IsIsogeny q := ⟨hfin, hf.1, hf.2.1⟩
  have hker : GroupScheme.kernelι q ≫ a = 1 := by
    have hmem : (GroupScheme.kernelι q).hom.hom ∈
        (SubgroupFunctor.range i).carrier (GroupScheme.kernel q).X := by
      rw [← hf.2.2.2, mem_range_kernelι_iff]
      exact (kernel_isPullback q).w
    change ∃ y : (GroupScheme.kernel q).X ⟶ N.X,
      y ≫ i.hom.hom = (GroupScheme.kernelι q).hom.hom at hmem
    obtain ⟨y, hy⟩ := hmem
    change i.hom.hom ≫ a.hom.hom = 1 at hi
    apply Grp.hom_ext
    change (GroupScheme.kernelι q).hom.hom ≫ a.hom.hom = 1
    rw [← hy, Category.assoc, hi, MonObj.comp_one]
  let Q : A ⟶ B := Additive.ofMul q
  let s : B ⟶ A := Additive.ofMul (IsogenyFactorization.lift hq a hker)
  have hfac : Q ≫ s = m • 𝟙 A := by
    have hid : groupHom (m • 𝟙 A) = a := by
      change (𝟙 A.toGrp) ^ m = (𝟙 A.toGrp) ^ (m : ℤ)
      rw [zpow_natCast]
    apply Additive.toMul.injective
    exact (IsogenyFactorization.fac hq a hker).trans hid.symm
  refine ⟨B, Q, s, hq, hfac, ?_, hf.2.2.2⟩
  have he : Q ≫ s ≫ Q = Q ≫ (m • 𝟙 B) := by
    rw [← Category.assoc, hfac, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.id_comp, Category.comp_id]
  exact congrArg Additive.ofMul (IsogenyFactorization.hom_ext hq
    (groupHom (s ≫ Q)) (groupHom (m • 𝟙 B)) (congrArg Additive.toMul he))

/-- Compare a kernel with its image under a monomorphism, on arbitrary test schemes. -/
private theorem kernel_test {G H D E : GroupScheme K}
    (f : G ⟶ H) (j : G ⟶ D) [Mono j.hom.hom] (q : D ⟶ E)
    (hk : SubgroupFunctor.range (GroupScheme.kernelι q) =
      SubgroupFunctor.range (GroupScheme.kernelι f ≫ j))
    {T : Over K} (x : T ⟶ G.X) :
    x ≫ f.hom.hom = 1 ↔ (x ≫ j.hom.hom) ≫ q.hom.hom = 1 := by
  rw [← mem_range_kernelι_iff, ← mem_range_kernelι_iff q, hk]
  change (∃ y : T ⟶ (GroupScheme.kernel f).X, y ≫ (GroupScheme.kernelι f).hom.hom = x) ↔
    ∃ y : T ⟶ (GroupScheme.kernel f).X,
      y ≫ (GroupScheme.kernelι f).hom.hom ≫ j.hom.hom = x ≫ j.hom.hom
  simp only [← Category.assoc, cancel_mono]

/-- The quotient by the kernel at a finite level has the same kernel on that level.
This tests equality on homomorphisms from any group scheme. -/
private theorem torsion_quotient (A : AbelianScheme K) (m : ℕ) (hm : m ≠ 0)
    {H : GroupScheme K} [IsFinite H.X.hom] [IsCommMonObj H.X]
    (f : GroupScheme.torsion A.toGrp (m : ℤ) ⟶ H) :
    ∃ (B : AbelianScheme K) (q : A ⟶ B) (s : B ⟶ A),
      IsIsogeny q ∧ q ≫ s = m • 𝟙 A ∧ s ≫ q = m • 𝟙 B ∧
      ∀ (D : GroupScheme K) (x : D ⟶ GroupScheme.torsion A.toGrp (m : ℤ)),
        x ≫ f = 1 ↔ x ≫ torsionMap (groupHom q) (m : ℤ) = 1 := by
  let j := GroupScheme.torsionι A.toGrp (m : ℤ)
  let i := GroupScheme.kernelι f ≫ j
  have ha := GroupScheme.multiplicationIsogeny _ A.toGrp A.smooth A.proper A.geometricallyConnected
    (m : ℤ) (Nat.cast_ne_zero.mpr hm)
  have : IsFinite (GroupScheme.torsion A.toGrp (m : ℤ)).X.hom :=
    MorphismProperty.of_isPullback (torsion_isPullback_scheme A.toGrp (m : ℤ)) ha.1
  have : IsFinite (GroupScheme.kernel f).X.hom := by
    rw [← Over.w (GroupScheme.kernelι f).hom.hom]
    infer_instance
  have : Mono i.hom.hom := inferInstanceAs
    (Mono ((GroupScheme.kernelι f).hom.hom ≫ (GroupScheme.torsionι A.toGrp (m : ℤ)).hom.hom))
  have hi : i.hom.hom ≫ (GroupScheme.multiplication A.toGrp (m : ℤ)).hom.hom = 1 := by
    have hj : j.hom.hom ≫ (GroupScheme.multiplication A.toGrp (m : ℤ)).hom.hom = 1 :=
      (kernel_isPullback _).w
    change ((GroupScheme.kernelι f).hom.hom ≫ j.hom.hom) ≫ _ = 1
    rw [Category.assoc, hj, MonObj.comp_one]
  obtain ⟨B, q, s, hq, hqs, hsq, hk⟩ := quotient A i m hm hi
  refine ⟨B, q, s, hq, hqs, hsq, fun D x => ?_⟩
  have ht := kernel_test f (GroupScheme.torsionι A.toGrp (m : ℤ)) (groupHom q) hk x.hom.hom
  have he : x ≫ f = 1 ↔ x ≫ GroupScheme.torsionι A.toGrp (m : ℤ) ≫ groupHom q = 1 := by
    rw [Category.assoc] at ht
    exact ⟨fun h => Grp.hom_ext _ _ (ht.mp (congrArg (fun b => b.hom.hom) h)),
      fun h => Grp.hom_ext _ _ (ht.mpr (congrArg (fun b => b.hom.hom) h))⟩
  rw [he, ← torsionMap_ι, ← Category.assoc]
  constructor
  · intro h
    apply torsion_hom_ext (m : ℤ)
    rw [h]
    apply Grp.hom_ext
    exact (MonObj.one_comp _).symm
  · intro h
    rw [h]
    apply Grp.hom_ext
    exact MonObj.one_comp _

end Geometry

section Towers

variable {R : CommRingCat.{u}} {p : ℕ} [Fact p.Prime]
    {G H J : PDivisibleGroup R p} {n : ℕ}

/-- A scalar composite is zero at the corresponding level, including level zero. -/
private theorem level_zero (f : G ⟶ H) (g : H ⟶ G) (h : f ≫ g = p ^ n • 𝟙 G) :
    f.app n ≫ g.app n = 0 := by
  rw [← PDivisibleGroup.Hom.comp_app, h, PDivisibleGroup.Hom.nsmul_app,
    PDivisibleGroup.Hom.id_app, G.level_nsmul_id_eq_zero]

/-- Dividing `g ≫ q` gives a map compatible with the original forward map. -/
private theorem triangle (f : G ⟶ H) (g : H ⟶ G) (q : G ⟶ J) (u : H ⟶ J)
    (hfg : f ≫ g = p ^ n • 𝟙 G) (hu : p ^ n • u = g ≫ q) : f ≫ u = q := by
  apply PDivisibleGroup.Hom.pPower_nsmul_injective n
  change p ^ n • (f ≫ u) = p ^ n • q
  rw [← Preadditive.comp_nsmul, hu, ← Category.assoc, hfg, Preadditive.nsmul_comp,
    Category.id_comp]

/-- Use `q ≫ v = f` to show that `u ≫ v` is the identity. -/
private theorem inverse (f : G ⟶ H) (g : H ⟶ G) (q : G ⟶ J) (u : H ⟶ J) (v : J ⟶ H)
    (hgf : g ≫ f = p ^ n • 𝟙 H) (hu : p ^ n • u = g ≫ q) (hv : q ≫ v = f) :
    u ≫ v = 𝟙 H := by
  apply PDivisibleGroup.Hom.pPower_nsmul_injective n
  change p ^ n • (u ≫ v) = p ^ n • 𝟙 H
  rw [← Preadditive.nsmul_comp, hu, Category.assoc, hv, hgf]

/-- Two isogenies out of the same tower with the same level kernel have isomorphic
codomains, compatibly with both forward and reverse maps. -/
private theorem compare (f : G ⟶ H) (g : H ⟶ G) (q : G ⟶ J) (s : J ⟶ G)
    (hfg : f ≫ g = p ^ n • 𝟙 G) (hgf : g ≫ f = p ^ n • 𝟙 H)
    (hqs : q ≫ s = p ^ n • 𝟙 G) (hsq : s ≫ q = p ^ n • 𝟙 J)
    (hk : ∀ (D : CommGroupScheme (Spec R)) (x : D ⟶ G.inclusions.obj n),
      x ≫ f.app n = 0 ↔ x ≫ q.app n = 0)
    (divide : ∀ (U V : PDivisibleGroup R p) (a : U ⟶ V),
      a.app n = 0 → ∃ b : U ⟶ V, p ^ n • b = a) :
    ∃ e : H ≅ J, f ≫ e.hom = q ∧ e.inv ≫ g = s := by
  have hgq : (g ≫ q).app n = 0 := (hk _ (g.app n)).mp (level_zero g f hgf)
  have hsf : (s ≫ f).app n = 0 := (hk _ (s.app n)).mpr (level_zero s q hsq)
  obtain ⟨u, hu⟩ := divide H J (g ≫ q) hgq
  obtain ⟨v, hv⟩ := divide J H (s ≫ f) hsf
  have hfu := triangle f g q u hfg hu
  have hqv := triangle q s f v hqs hv
  let e : H ≅ J := ⟨u, v, inverse f g q u v hgf hu hqv, inverse q s f v u hsq hv hfu⟩
  refine ⟨e, hfu, ?_⟩
  apply PDivisibleGroup.Hom.pPower_nsmul_injective n
  change p ^ n • (v ≫ g) = p ^ n • s
  rw [← Preadditive.nsmul_comp, hv, Category.assoc, hfg, Preadditive.comp_nsmul,
    Category.comp_id]

end Towers
end TowerRealization

open TowerRealization

theorem pDivisibleIsogenyRealization :
    PDivisibleIsogenyRealizationStatement.{u} := by
  intro p _ k _ _ _ A H f g n hfg hgf
  let F := pDivisibleGroupFunctor (CommRingCat.of k) p
  have : IsFinite (H.inclusions.obj n).X.hom := (H.finiteLocallyFree n).1
  obtain ⟨B, q, s, hq, hqs, hsq, hk⟩ := torsion_quotient A (p ^ n)
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero) (H := (H.inclusions.obj n).toGrp) (f.app n).toMul
  have hQS : F.map q ≫ F.map s = p ^ n • 𝟙 (F.obj A) := by
    rw [← F.map_comp, hqs, F.map_nsmul, F.map_id]
  have hSQ : F.map s ≫ F.map q = p ^ n • 𝟙 (F.obj B) := by
    rw [← F.map_comp, hsq, F.map_nsmul, F.map_id]
  have htest : ∀ (D : CommGroupScheme (Spec (CommRingCat.of k)))
      (x : D ⟶ (A.pDivisibleGroup p).inclusions.obj n),
      x ≫ f.app n = 0 ↔ x ≫ (F.map q).app n = 0 := by
    intro D x
    exact ⟨fun h => congrArg Additive.ofMul ((hk D.toGrp x.toMul).mp (congrArg Additive.toMul h)),
      fun h => congrArg Additive.ofMul ((hk D.toGrp x.toMul).mpr (congrArg Additive.toMul h))⟩
  obtain ⟨e, he, he'⟩ := TowerRealization.compare f g (F.map q) (F.map s) hfg hgf hQS hSQ
    htest (fun U V a => PDivisibleGroup.levelDivision p k U V a n)
  exact ⟨B, q, s, e, hq, hqs, hsq, he, he'⟩

end Langlands.AbelianScheme
