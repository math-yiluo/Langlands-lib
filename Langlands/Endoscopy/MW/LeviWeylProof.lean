import Langlands.Endoscopy.MW.LeviWeyl
import Langlands.Endoscopy.MW.ParabolicProof
import Langlands.GroupScheme.Rational.LeviParabolicFiniteProof
import Langlands.GroupScheme.Rational.MaximalTorusParameterExistenceProof
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization

/-! # Finite rational Weyl sets and their composition -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise

universe u

namespace Langlands.Endoscopy.MW

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {T : Over (Spec (CommRingCat.of F))}

theorem twistedConjugate_mul (g h : rationalPoints G) (x : T ⟶ G.X) :
    twistedConjugate θ (g * h) x = twistedConjugate θ g (twistedConjugate θ h x) := by
  simp only [twistedConjugate, constantPoint_mul, MonObj.mul_comp, mul_inv_rev, mul_assoc]

theorem twistedConjugate_one (x : T ⟶ G.X) : twistedConjugate θ 1 x = x := by
  rw [twistedConjugate, constantPoint_one, MonObj.one_comp, inv_one, one_mul, mul_one]

theorem twistedConjugate_ratio (g z : rationalPoints G) (x : T ⟶ G.X) :
    twistedConjugate θ g x * (G.constantPoint (twistedConjugate θ g z) T)⁻¹ =
      G.constantPoint g T * (x * (G.constantPoint z T)⁻¹) * (G.constantPoint g T)⁻¹ := by
  unfold twistedConjugate
  rw [constantPoint_rationalPoint, constantPoint_mul, constantPoint_mul, constantPoint_inv,
    constantPoint_comp θ.hom]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

namespace LeviSpace

open SubgroupFunctor (range range_comp_innerIso_eq)
open MaximalTorusParameterExistence

variable {A B C : LeviSpace θ} {g h : rationalPoints G}

private theorem range_iff (A B : LeviSpace θ) (g : rationalPoints G) :
    range (A.m ≫ (G.innerIso g).hom) = range B.m ↔
    ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X),
      G.constantPoint g U * x * (G.constantPoint g U)⁻¹ ∈ (range B.m).carrier U ↔
      x ∈ (range A.m).carrier U := by
  constructor
  · intro he U x
    rw [← he, mem_range_comp_innerIso_iff, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
      one_mul, inv_mul_cancel_right]
  · intro he
    ext U x
    rw [mem_range_comp_innerIso_iff, ← he U ((G.constantPoint g U)⁻¹ * x * G.constantPoint g U),
      ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

private theorem ratio_iff (o : B.toParabolicPair.Origin θ)
    (ho : o.z = twistedConjugate θ g A.origin.z) (x : T ⟶ G.X) :
    (twistedConjugate θ g x ∈ B.leviPoints θ T ↔ x ∈ A.leviPoints θ T) ↔
    (G.constantPoint g T * (x * (G.constantPoint A.origin.z T)⁻¹) *
      (G.constantPoint g T)⁻¹ ∈ (range B.m).carrier T ↔
        x * (G.constantPoint A.origin.z T)⁻¹ ∈ (range A.m).carrier T) := by
  rw [B.levi_iff o, A.levi_iff A.origin, ho, twistedConjugate_ratio]

theorem transports_iff (A B : LeviSpace θ) (g : rationalPoints G) :
    A.Transports B g ↔ range (A.m ≫ (G.innerIso g).hom) = range B.m ∧
      twistedConjugate θ g A.origin.z ∈ B.leviPoints θ (Over.mk (𝟙 _)) := by
  rw [range_iff]
  constructor
  · intro hg
    have hz := (hg _ A.origin.z).mpr ((A.origin_iff _).mpr ⟨A.origin, rfl⟩)
    refine ⟨?_, hz⟩
    obtain ⟨o, ho⟩ := (B.origin_iff _).mp hz
    intro U x
    have hx := (ratio_iff (A := A) (B := B) o ho (x * G.constantPoint A.origin.z U)).mp
      (hg U _)
    rwa [mul_inv_cancel_right] at hx
  · rintro ⟨he, hz⟩ U x
    obtain ⟨o, ho⟩ := (B.origin_iff _).mp hz
    exact (ratio_iff (A := A) (B := B) o ho x).mpr (he U _)

theorem Transports.range_eq (hg : A.Transports B g) :
    range (A.m ≫ (G.innerIso g).hom) = range B.m := ((transports_iff A B g).mp hg).1

theorem Transports.conj_mem (hg : A.Transports B g) (x : rationalPoints G) :
    g * x * g⁻¹ ∈ B.points ↔ x ∈ A.points := by
  have hx := (range_iff A B g).mp hg.range_eq _ x
  rw [constantPoint_rationalPoint] at hx
  exact hx

theorem Transports.mul (hh : B.Transports C h) (hg : A.Transports B g) :
    A.Transports C (h * g) := by
  intro U x
  rw [twistedConjugate_mul, hh U, hg U]

theorem Transports.inv (hg : A.Transports B g) : B.Transports A g⁻¹ := by
  intro U x
  rw [← hg U, ← twistedConjugate_mul, mul_inv_cancel, twistedConjugate_one]

theorem transports_of_mem (hg : g ∈ A.points) : A.Transports A g := by
  apply (transports_iff A A g).mpr
  refine ⟨range_comp_innerIso_eq ((range A.m).le_normalizer _ hg), ?_⟩
  have hz := (A.origin_iff A.origin.z).mpr ⟨A.origin, rfl⟩
  have hh := (hz.2 _ (𝟙 _) g⁻¹).mpr (A.points.inv_mem hg)
  rw [Category.id_comp, GrpObj.inv_comp] at hh
  rw [A.levi_iff A.origin, twistedConjugate, constantPoint_rationalPoint,
    constantPoint_rationalPoint, mul_assoc, mul_assoc]
  rw [mul_assoc] at hh
  exact A.points.mul_mem hg hh

theorem coset_eq (A : LeviSpace θ) (g h : rationalPoints G) :
    A.coset g = A.coset h ↔ g⁻¹ * h ∈ A.points := by
  constructor
  · intro he
    change h ∈ A.coset g
    rw [he]
    exact show h⁻¹ * h ∈ A.points by rw [inv_mul_cancel]; exact A.points.one_mem
  · intro hm
    ext k
    change g⁻¹ * k ∈ A.points ↔ h⁻¹ * k ∈ A.points
    have hh : (g⁻¹ * h) * (h⁻¹ * k) ∈ A.points ↔ h⁻¹ * k ∈ A.points :=
      A.points.mul_mem_cancel_left hm
    rwa [mul_assoc, mul_inv_cancel_left] at hh

theorem coset_one (A : LeviSpace θ) : A.coset 1 = ↑A.points := by
  ext x
  change (1 : rationalPoints G)⁻¹ * x ∈ A.points ↔ x ∈ A.points
  rw [inv_one, one_mul]

theorem coset_mem (A B : LeviSpace θ) (g : rationalPoints G) :
    A.coset g ∈ A.weyl B ↔ A.Transports B g := by
  constructor
  · rintro ⟨h, hh, he⟩
    have hm := (A.coset_eq h g).mp he.symm
    simpa only [mul_inv_cancel_left] using hh.mul (transports_of_mem hm)
  · exact fun hg => ⟨g, hg, rfl⟩

theorem Transports.coset_inv (hg : A.Transports B g) :
    (A.coset g)⁻¹ = B.coset g⁻¹ := by
  ext x
  change g⁻¹ * x⁻¹ ∈ A.points ↔ (g⁻¹)⁻¹ * x ∈ B.points
  rw [← mul_inv_rev, A.points.inv_mem_iff, inv_inv, ← hg.conj_mem, ← mul_assoc,
    mul_inv_cancel_right]

private theorem coset_mul_aux {K : Type*} [Group K] (M N : Subgroup K) (g h : K)
    (hc : ∀ y ∈ N, g⁻¹ * y * g ∈ M) :
    {a | h⁻¹ * a ∈ N} * {b | g⁻¹ * b ∈ M} = {x | (h * g)⁻¹ * x ∈ M} := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change (h * g)⁻¹ * (a * b) ∈ M
    rw [mul_inv_rev]
    simpa only [mul_assoc, mul_inv_cancel_left] using
      M.mul_mem (hc (h⁻¹ * a) ha) (show g⁻¹ * b ∈ M from hb)
  · intro hx
    refine ⟨h, ?_, h⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
    · exact show h⁻¹ * h ∈ N by rw [inv_mul_cancel]; exact N.one_mem
    · change (h * g)⁻¹ * x ∈ M at hx
      rw [mul_inv_rev, mul_assoc] at hx
      exact hx

theorem Transports.coset_mul (hg : A.Transports B g) (h : rationalPoints G) :
    B.coset h * A.coset g = A.coset (h * g) := by
  apply coset_mul_aux A.points B.points g h
  intro y hy
  simpa only [inv_inv] using (hg.inv.conj_mem y).mpr hy

private theorem mem_of_range_eq (i : P ⟶ G) [Mono i.hom.hom]
    (he : range (i ≫ (G.innerIso g).hom) = range (i ≫ (G.innerIso h).hom)) :
    g⁻¹ * h ∈ (range i).normalizer.rationalPoints := by
  have he' : range (i ≫ (G.innerIso (g⁻¹ * h)).hom) = range i := by
    apply (SubgroupFunctor.range_comp_iso_eq_iff _ _ (G.innerIso g)).mp
    rw [Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left, he]
  have hi : (range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have : IsIso (G.innerIso (g⁻¹ * h)).hom.hom.hom :=
    (inferInstance : IsIso ((Grp.forget _).mapIso (G.innerIso (g⁻¹ * h))).hom)
  have hj : (range i).IsRepresentedBy (i ≫ (G.innerIso (g⁻¹ * h)).hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, he'⟩
  exact SubgroupFunctor.mem_normalizer_range_of_innerIso (hj.isoOfIsRepresentedBy hi)
    (hj.isoOfIsRepresentedBy_hom_comp hi).symm

theorem coset_eq_of_parabolic (hg : A.Transports B g) (hh : A.Transports B h)
    (he : range (A.i ≫ (G.innerIso g).hom) = range (A.i ≫ (G.innerIso h).hom)) :
    A.coset g = A.coset h := by
  have := A.mono_i
  have := A.mono_m
  rw [A.coset_eq]
  exact (A.joint_iff _).mp ⟨mem_of_range_eq A.i he,
    mem_of_range_eq A.m (hg.range_eq.trans hh.range_eq.symm)⟩

theorem Transports.exists_levi (hg : A.Transports B g) :
    ∃ l : B.M ⟶ A.P, IsRationalLeviSubgroup l ∧ l ≫ A.i ≫ (G.innerIso g).hom = B.m := by
  have := A.mono_m
  have := B.mono_m
  have : IsIso (G.innerIso g).hom.hom.hom :=
    (inferInstance : IsIso ((Grp.forget _).mapIso (G.innerIso g)).hom)
  have hi : (range B.m).IsRepresentedBy B.m := ⟨inferInstance, rfl⟩
  have hj : (range B.m).IsRepresentedBy (A.m ≫ (G.innerIso g).hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, hg.range_eq⟩
  refine ⟨_, A.levi.iso_comp (hi.isoOfIsRepresentedBy hj), ?_⟩
  rw [Category.assoc, ← Category.assoc A.l]
  exact hi.isoOfIsRepresentedBy_hom_comp hj

theorem weyl_finite (A B : LeviSpace θ) : (A.weyl B).Finite := by
  classical
  obtain ⟨N, hN⟩ := leviParabolicFinite F G B.reductive B.P B.M B.i B.l B.parabolic B.levi
  by_contra hi
  let f : Fin (N + 1) ↪ A.weyl B :=
    Fin.valEmbedding.trans (Set.Infinite.natEmbedding _ hi)
  choose k hk he using (fun i => show ∃ g, A.Transports B g ∧ (f i).val = A.coset g from (f i).2)
  choose l hl hl' using fun i => (hk i).exists_levi
  apply Nat.not_succ_le_self N
  refine hN (N + 1) (fun _ => A.P) (fun i => A.i ≫ (G.innerIso (k i)).hom) l
    (fun i => A.parabolic.comp_iso _) hl hl' ?_
  intro i j hij
  apply f.injective
  exact Subtype.ext ((he i).trans ((coset_eq_of_parabolic (hk i) (hk j) hij).trans (he j).symm))

theorem transports_one (A : LeviSpace θ) : A.Transports A 1 :=
  transports_of_mem A.points.one_mem

theorem Transports.left_id (hg : A.Transports B g) :
    (↑B.points : Set (rationalPoints G)) * A.coset g = A.coset g := by
  rw [← B.coset_one, hg.coset_mul, one_mul]

theorem Transports.right_id (_hg : A.Transports B g) :
    A.coset g * (↑A.points : Set (rationalPoints G)) = A.coset g := by
  rw [← A.coset_one, (A.transports_one).coset_mul, mul_one]

theorem Transports.inv_mul (hg : A.Transports B g) :
    (A.coset g)⁻¹ * A.coset g = ↑A.points := by
  rw [hg.coset_inv, hg.coset_mul, inv_mul_cancel, A.coset_one]

theorem Transports.mul_inv (hg : A.Transports B g) :
    A.coset g * (A.coset g)⁻¹ = ↑B.points := by
  rw [hg.coset_inv, hg.inv.coset_mul, mul_inv_cancel, B.coset_one]

end LeviSpace

theorem leviWeyl : LeviWeylStatement.{u} := by
  intro F _ G θ A B
  refine ⟨A.transports_iff B, A.coset_eq, A.coset_mem B, A.weyl_finite B, ?_,
    fun g hg => ⟨hg.inv, hg.coset_inv, hg.inv_mul, hg.mul_inv, hg.right_id, hg.left_id⟩,
    fun C g h hg hh => ⟨hh.mul hg, hg.coset_mul h⟩⟩
  rw [← A.coset_one, A.coset_mem]
  exact A.transports_one

end Langlands.Endoscopy.MW
