import Langlands.Endoscopy.Weighted.FacetGeometricResidualModel
import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetOriginInertiaAverage
import Langlands.Endoscopy.Weighted.FacetOriginDescent
import Langlands.Endoscopy.Weighted.FacetOriginInertiaFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Langlands.Endoscopy.Weighted.FacetLiftGradeProof
import Langlands.Endoscopy.Weighted.TameRootStage
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.IntegralModel.GeometricReduction
import Langlands.GroupScheme.Rational.FrobeniusSplitRank

/-! # Comparing split ranks by two reductions of inertia-fixed sections -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology LocalGalois.Separable
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace ResidualModel

/-- Restrict the first reduction to the inverse image of the torus and
factor the resulting map through the second reduction. -/
private theorem quotient_of_reductions
    {A : Type*} {X : Type*} {Y : Type*} {T : Type*} [Group A] [Group X] [Group Y] [Group T]
    (r : A →* X) (s : A →* Y) (j : T →* X) (hj : Function.Injective j)
    (p q : ℕ) (φ : Y →* Y)
    (ht : ∀ t : T, ∀ n : ℕ, t ^ (p ^ n) = 1 → t = 1)
    (hr : ∀ a : A, r a = 1 → ∃ n : ℕ, s a ^ (p ^ n) = 1)
    (hs : ∀ a : A, s a = 1 → ∃ n : ℕ, r a ^ (p ^ n) = 1)
    (hlift : ∀ t : T, ∃ a : A, r a = j t)
    (hf : ∀ (a : A) (t : T), r a = j t → ∃ b : A, r b = j (t ^ q) ∧ s b = φ (s a)) :
    ∃ (H : Subgroup Y) (π : H →* T), Function.Surjective π ∧
      (∀ x : H, π x = 1 → ∃ n : ℕ, x ^ (p ^ n) = 1) ∧
      (∀ x : H, ∃ y : H, y.val = φ x.val ∧ π y = π x ^ q) := by
  let U := j.range.comap r
  let g : U →* j.range := (r.comp U.subtype).codRestrict j.range (fun x => x.property)
  let t := (MonoidHom.ofInjective hj).symm.toMonoidHom.comp g
  let f := s.comp U.subtype
  have he (x : U) : j (t x) = r x.val := MonoidHom.apply_ofInjective_symm hj (g x)
  have hk : f.rangeRestrict.ker ≤ t.ker := by
    intro x hx
    obtain ⟨n, hn⟩ := hs x.val (congrArg Subtype.val (show f.rangeRestrict x = 1 from hx))
    apply ht (t x) n
    apply hj
    rw [map_pow, he, map_one, hn]
  let π := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨t, hk⟩
  have hπ (x : U) : π (f.rangeRestrict x) = t x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨f.range, π, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨a, ha⟩ := hlift z
    let x : U := ⟨a, z, ha.symm⟩
    refine ⟨f.rangeRestrict x, hj ?_⟩
    rw [hπ, he]
    exact ha
  · intro z hz
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective z
    rw [hπ] at hz
    obtain ⟨n, hn⟩ := hr x.val (by rw [← he, hz, map_one])
    exact ⟨n, Subtype.ext hn⟩
  · intro z
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective z
    obtain ⟨b, hb, hb'⟩ := hf x.val (t x) (he x).symm
    let y : U := ⟨b, (t x) ^ q, hb.symm⟩
    refine ⟨f.rangeRestrict y, hb', hj ?_⟩
    rw [hπ, hπ, he]
    exact hb

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} {Γ : GeometricGrading t v w}
  {M : Residual t v} {L : M.Grading}

local notation "Ω" => AlgebraicClosure k
local notation "T" I => splitTorus (Spec (CommRingCat.of k)) I

open GeometricFixer

private theorem frobenius_apply (z : Ω) : arithmeticFrobenius k z = z ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

private theorem frobenius_split {I : Type r} [Finite I] (x : GeometricLie.Points Ω (T I)) :
    arithmeticFrobenius k • x = x ^ Nat.card k := by
  let e := splitTorus.affinePointsEquiv I (algebraBaseMap k Ω)
  apply e.injective
  rw [map_pow]
  funext i
  let p := CommGroupScheme.groupHom (splitTorus.proj (Spec (CommRingCat.of k)) I i)
  let A := CommAlgCat.of k Ω
  let d := Gm.affineUnitsEquiv (CommRingCat.of k) A
  change d ((arithmeticFrobenius k • x) ≫ p.hom.hom) = d (x ≫ p.hom.hom) ^ Nat.card k
  rw [← frobenius_comp]
  have h := Gm.affineUnitsEquiv_naturality (CommRingCat.of k)
    (A := A) (B := A) (CommAlgCat.ofHom (arithmeticFrobenius k).toAlgHom) (x ≫ p.hom.hom)
  refine h.trans ?_
  apply Units.ext
  exact frobenius_apply _

/-- The point map from a split torus in the connected fixed group to
the split chart is injective, fixed by the grading automorphism and
equivariant for the two Frobenius actions. -/
private theorem torus_map (hL : L.Descends Γ) {I : Type r} [Finite I]
    (i : (T I) ⟶ identityComponent L.C) (hi : IsClosedSubgroup i) :
    ∃ j : (I → Ωˣ) →* GeometricLie.Points Ω Γ.S.G,
      Function.Injective j ∧ (∀ z, Γ.S.autPoints Γ.θ (j z) = j z) ∧
        ∀ z, Γ.twistPoints (arithmeticFrobenius k • j z) = j (z ^ Nat.card k) := by
  obtain ⟨ψ, ψC, -, -, hj, hf⟩ := hL
  let e := (splitTorus.affinePointsEquiv I (algebraBaseMap k Ω)).symm
  let l := i ≫ identityComponentι L.C
  have hl : IsClosedSubgroup l := hi.comp (IdentityComponent.isClosedSubgroup_identityComponentι _)
  let _ : Mono l.hom.hom := hl.mono_overHom
  let b := (pointComp l Ω).comp e.toMonoidHom
  let j := (pointTransfer L Γ ψ).comp ((pointComp L.j Ω).comp b)
  refine ⟨j, ?_, ?_, ?_⟩
  · intro x y h
    apply e.injective
    apply (cancel_mono l.hom.hom).mp
    exact comp_j_injective L (pointTransfer_injective L Γ ψ h)
  · intro z
    change Γ.S.autPoints Γ.θ (pointTransfer L Γ ψ (b z ≫ L.j.hom.hom)) =
      pointTransfer L Γ ψ (b z ≫ L.j.hom.hom)
    rw [pointTransfer_comp_j hj, Γ.autPoints_fixedPoint]
  · intro z
    change Γ.twistPoints (arithmeticFrobenius k •
        pointTransfer L Γ ψ (((e z) ≫ l.hom.hom) ≫ L.j.hom.hom)) =
      pointTransfer L Γ ψ (((e (z ^ Nat.card k)) ≫ l.hom.hom) ≫ L.j.hom.hom)
    have hf' (x : GeometricLie.Points Ω L.G) :
        Γ.twistPoints (arithmeticFrobenius k • pointTransfer L Γ ψ x) =
          pointTransfer L Γ ψ (arithmeticFrobenius k • x) := (hf x).symm
    rw [hf', frobenius_comp, frobenius_comp, frobenius_split, map_pow]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {N : ℕ}

local notation "K" => SeparableClosure F

open GaloisPointComparison

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sections_eq (G : GroupScheme (Spec (CommRingCat.of F)))
    (z : rationalPoints (baseChanged F K G)) :
    (sectionsEquiv G).symm z = baseChangeCoeffEquiv F K G z := by
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv F K G K
    (AffineWeil.sectionsCoeffEquiv K (baseChanged F K G) z)).left =
    (baseChangeCoeffEquiv F K G z).left
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
    baseChangeCoeffEquiv_left]

variable {S : SplitChart R k} (O : C.OriginModel S)
variable (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))

/-- The generic point of an origin section, conjugated back by the toral shift. -/
def shifted (x : O.model.integralSections) : GeometricLie.Points K C.G :=
  (C.point h)⁻¹ * baseChangeCoeffEquiv F K C.G (O.model.integralPointMap x) * C.point h

private theorem shifted_section (x : O.model.integralSections) :
    O.model.integralPointMap x =
      sectionsEquiv C.G (C.point h * shifted O h x * (C.point h)⁻¹) := by
  unfold shifted
  rw [← sections_eq, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right,
    MulEquiv.apply_symm_apply]

private theorem shifted_galois {σ : Gal(K/F)} {x y : O.model.integralSections}
    (hy : O.IsGaloisImage σ (C.originCorrection h σ) x y) :
    shifted O h y = σ • shifted O h x := by
  unfold shifted
  unfold Chart.OriginModel.IsGaloisImage at hy
  rw [← sections_eq, ← sections_eq, hy, Chart.originCorrection,
    smul_mul', smul_mul', smul_inv']
  group

/-- Origin sections whose shifted generic points are fixed by every element of inertia. -/
def inertiaSections : Subgroup O.model.integralSections where
  carrier := {x | ∀ σ ∈ separableInertia F, σ • shifted O h x = shifted O h x}
  one_mem' := by
    intro σ _
    simp [shifted]
  mul_mem' := by
    intro x y hx hy σ hσ
    have he : shifted O h (x * y) = shifted O h x * shifted O h y := by
      simp only [shifted, map_mul]
      group
    rw [he, smul_mul', hx σ hσ, hy σ hσ]
  inv_mem' := by
    intro x hx σ hσ
    have he : shifted O h x⁻¹ = (shifted O h x)⁻¹ := by
      simp only [shifted, map_inv]
      group
    rw [he, smul_inv', hx σ hσ]

private theorem shifted_mem {σ : Gal(K/F)} {x y : O.model.integralSections}
    (hx : x ∈ inertiaSections O h)
    (hy : O.IsGaloisImage σ (C.originCorrection h σ) x y) : y ∈ inertiaSections O h := by
  intro τ hτ
  have ht : σ⁻¹ * τ * σ ∈ separableInertia F := by
    simpa only [inv_inv] using (separableInertia_normal F).conj_mem τ hτ σ⁻¹
  rw [shifted_galois O h hy, ← mul_smul,
    show τ * σ = σ * (σ⁻¹ * τ * σ) by group, mul_smul, hx _ ht]

private theorem shifted_stable (ht : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    (σ : Gal(K/F)) (x : inertiaSections O h) :
    ∃ y : inertiaSections O h, shifted O h y.val = σ • shifted O h x.val := by
  obtain ⟨τ, s, hτ, hσ, -⟩ := LiftGrade.exists_realizedBy B σ
  have hreal : τ.RealizedBy B σ := ⟨s, hτ, hσ⟩
  obtain ⟨y, hy⟩ := O.exists_isGaloisImage ht hreal hv hh x.val
  exact ⟨⟨y, shifted_mem O h x.property hy⟩, shifted_galois O h hy⟩

open OriginFibre

private theorem shifted_of_fibre {z : GeometricLie.Points Ω S.G}
    {g : GeometricLie.Points K C.G} (hg : g ∈ fibre O h z) :
    ∃ x : O.model.integralSections, O.reduce x = z ∧ shifted O h x = g := by
  obtain ⟨x, hx, hx'⟩ := hg
  refine ⟨x, hx, ?_⟩
  unfold shifted
  rw [hx', ← sections_eq, MulEquiv.symm_apply_apply]
  group

private theorem stable_fibre (O : C.OriginModel Γ.S)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : t.Position v)
    (hd : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    (hΓ : Γ.Standard) (hh : C.Shift v h) {z : GeometricLie.Points Ω Γ.S.G}
    (hz : Γ.S.autPoints Γ.θ z = z) :
    ∀ σ ∈ separableInertia F, ∀ g ∈ fibre O h z, σ • g ∈ fibre O h z := by
  intro σ hσ g hg
  obtain ⟨x, hx, rfl⟩ := shifted_of_fibre O h hg
  obtain ⟨τ, s, hτ, hσ', he⟩ := LiftGrade.exists_realizedBy B σ
  have hreal : τ.RealizedBy B σ := ⟨s, hτ, hσ'⟩
  have hγ := he.trans ((B.residueAut_eq_one_iff σ).mpr hσ)
  obtain ⟨y, hy⟩ := O.exists_isGaloisImage ht hreal hv hh x
  refine ⟨y, ?_, ?_⟩
  · rw [O.reduce_of_isGaloisImage_inertia hp hr ht hv hd hΓ hh hreal hγ x y hy
      (by rw [hx, hz]), hx]
  · rw [← shifted_galois O h hy, shifted_section O h y]

private theorem fibre_mul {z w : GeometricLie.Points Ω S.G} {a b : GeometricLie.Points K C.G}
    (ha : a ∈ fibre O h z) (hb : b ∈ fibre O h w) : a * b ∈ fibre O h (z * w) := by
  obtain ⟨x, hx, rfl⟩ := shifted_of_fibre O h ha
  obtain ⟨y, hy, rfl⟩ := shifted_of_fibre O h hb
  refine ⟨x * y, by rw [map_mul, hx, hy], ?_⟩
  rw [shifted_section O h (x * y)]
  have he : shifted O h (x * y) = shifted O h x * shifted O h y := by
    simp only [shifted, map_mul]
    group
  rw [he]

private theorem fibre_inv {z : GeometricLie.Points Ω S.G} {a : GeometricLie.Points K C.G}
    (ha : a ∈ fibre O h z) : a⁻¹ ∈ fibre O h z⁻¹ := by
  obtain ⟨x, hx, rfl⟩ := shifted_of_fibre O h ha
  refine ⟨x⁻¹, by rw [map_inv, hx], ?_⟩
  rw [shifted_section O h x⁻¹]
  have he : shifted O h x⁻¹ = (shifted O h x)⁻¹ := by
    simp only [shifted, map_inv]
    group
  rw [he]

/-- A stabilizer of one lift preserves the fibre, since the kernel
fibre is stable under the full Galois group. Adding inertia still
preserves the fibre and gives an open subgroup containing inertia. -/
private theorem fixed_lift (O : C.OriginModel Γ.S)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : t.Position v)
    (hd : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    (hΓ : Γ.Standard) (hh : C.Shift v h) {z : GeometricLie.Points Ω Γ.S.G}
    (hst : ∀ σ ∈ separableInertia F, ∀ g ∈ fibre O h z, σ • g ∈ fibre O h z)
    (p : TameParameters B (fibre O h z)) :
    ∃ x : inertiaSections O h, O.reduce x.val = z := by
  have h1 : (1 : GeometricLie.Points Ω Γ.S.G) ∈ Γ.FixedPoints :=
    ⟨map_one (Γ.S.autPointsHom Γ.θ), map_one Γ.twistedFrobeniusHom⟩
  have hk := OriginFibre.stable O hp hr ht hv hd hΓ hh h1
  obtain ⟨g, hg⟩ := fibre_nonempty O h z
  let E := MulAction.stabilizer Gal(K/F) g ⊔ separableInertia F
  have ho : IsOpen (E : Set Gal(K/F)) :=
    Subgroup.isOpen_mono le_sup_left (isOpen_point_stabilizer C.G g)
  have hs : ∀ σ ∈ E, ∀ b ∈ fibre O h z, σ • b ∈ fibre O h z := by
    intro σ hσ b hb
    obtain ⟨τ, hτ, δ, hδ, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hσ
    have hker : g⁻¹ * (δ • b) ∈ fibre O h 1 := by
      simpa only [inv_mul_cancel] using fibre_mul O h (fibre_inv O h hg) (hst δ hδ b hb)
    have hmul := fibre_mul O h hg (hk τ _ hker)
    rw [smul_mul', smul_inv', MulAction.mem_stabilizer_iff.mp hτ, mul_inv_cancel_left,
      mul_one] at hmul
    rw [mul_smul]
    exact hmul
  obtain ⟨b, hb, hfix⟩ := p.exists_inertia_fixed E ho le_sup_right hs
  obtain ⟨x, hx, rfl⟩ := shifted_of_fibre O h hb
  exact ⟨⟨x, hfix⟩, hx⟩

private theorem frobenius_residue {σ : Gal(K/F)}
    (hσ : (frobeniusOperator k).RealizedBy B σ) :
    ∀ z, separableResidueHom F σ z = z ^ Nat.card 𝓀[F] := by
  have he : B.residueAut σ = arithmeticFrobenius k :=
    ((TransportGeneration.realizedBy_iff B _ _).mp hσ).1
  intro z
  apply B.extensionIntegersResidue.injective
  rw [map_pow, show Nat.card 𝓀[F] = Nat.card k from A.card, ← frobenius_apply, ← he]
  exact (B.residueAut_extensionIntegersResidue σ z).symm

private theorem no_primary_torsion {I : Type r} (x : I → Ωˣ) (n : ℕ)
    (hx : x ^ (ringChar 𝓀[F] ^ n) = 1) (A : FieldFrame k F) : x = 1 := by
  let _ : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  rw [show ringChar 𝓀[F] = ringChar k from A.ringChar_residue] at hx
  funext i
  apply Units.ext
  apply (iterateFrobenius Ω (ringChar k) n).injective
  change (x i).val ^ (ringChar k ^ n) = (1 : Ω) ^ (ringChar k ^ n)
  rw [one_pow]
  exact congrArg (fun u : Ωˣ => u.val) (congrFun hx i)

private theorem compare (hred : IntegralModel.GeometricReductionStatement.{u})
    (hrank : FrobeniusSplitRankStatement.{u,r}) (O : C.OriginModel Γ.S)
    (ht : C.Realizes t) (hv : t.Position v) (hΓ : Γ.Standard) (hh : C.Shift v h)
    (hL : L.Descends Γ)
    (hlift : ∀ z : GeometricLie.Points Ω Γ.S.G, Γ.S.autPoints Γ.θ z = z →
      ∃ x : inertiaSections O h, O.reduce x.val = z) :
    ∃ 𝒢 : LocalFieldIntegralModel F C.G, 𝒢.IsSmooth ∧
      splitRank (identityComponent L.C) ≤ splitRank 𝒢.specialFibre := by
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B (frobeniusOperator k)
  obtain ⟨𝒢, hs, ρ, φ, hφ, he, hk, hk'⟩ := hred F C.G O.model (C.point h)
    (inertiaSections O h) (fun τ hτ x => x.property τ hτ)
    (shifted_stable O h ht hv hh) σ (frobenius_residue hσ)
  let _ : Smooth 𝒢.group.X.hom := hs
  let _ : Smooth 𝒢.specialFibre.X.hom := by
    change Smooth (Limits.pullback.snd 𝒢.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  let _ : IsAffineHom 𝒢.specialFibre.X.hom := by
    change IsAffineHom (Limits.pullback.snd 𝒢.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  refine ⟨𝒢, hs, ?_⟩
  unfold splitRank
  refine iSup_le fun I => iSup_le fun hI => iSup_le fun i => iSup_le fun hi => ?_
  obtain ⟨j, hj, hθ, hjφ⟩ := torus_map hL i hi
  let r := O.reduce.comp (inertiaSections O h).subtype
  let Φ := GaloisPoint.conjugate 𝓀[F] (AlgebraicClosure 𝓀[F]) 𝒢.specialFibre φ
  have hk₁ (x) (hx : r x = 1) : ∃ n : ℕ, ρ x ^ (ringChar 𝓀[F] ^ n) = 1 :=
    hk x (O.special.injective (hx.trans (map_one O.special).symm))
  have hk₂ (x) (hx : ρ x = 1) : ∃ n : ℕ, r x ^ (ringChar 𝓀[F] ^ n) = 1 := by
    obtain ⟨n, hn⟩ := hk' x hx
    refine ⟨n, ?_⟩
    change O.special (O.model.reduction x.val) ^ _ = 1
    rw [← map_pow, hn, map_one]
  have hF (x : inertiaSections O h) (z : I → Ωˣ) (hx : r x = j z) :
      ∃ y : inertiaSections O h, r y = j (z ^ Nat.card 𝓀[F]) ∧ ρ y = Φ (ρ x) := by
    obtain ⟨y, hy⟩ := O.exists_isGaloisImage ht hσ hv hh x.val
    let y' : inertiaSections O h := ⟨y, shifted_mem O h x.property hy⟩
    refine ⟨y', ?_, he x y' (shifted_galois O h hy)⟩
    change O.reduce x.val = j z at hx
    change O.reduce y = _
    rw [O.reduce_conj_frobenius ht hv hΓ hσ hh x.val y hy, hx, hjφ,
      show Nat.card 𝓀[F] = Nat.card k from A.card]
  obtain ⟨H, π, hπ, hker, hf⟩ := quotient_of_reductions r ρ j hj (ringChar 𝓀[F])
    (Nat.card 𝓀[F]) Φ (fun x n hx => no_primary_torsion x n hx A)
    hk₁ hk₂ (fun z => hlift (j z) (hθ z)) hF
  exact hrank 𝒢.specialFibre φ hφ
    ((Algebra.ringChar_eq k Ω).symm.trans A.ringChar_residue.symm) H π hπ hker hf

end ResidualModel

open OriginFibre ResidualModel

/-- Tame coordinates on inertia-stable fibres and the two comparisons give
the required model, chosen before taking the supremum over split tori. -/
theorem geometricResidualModel_of_parameters
    (hred : IntegralModel.GeometricReductionStatement.{u})
    (hrank : FrobeniusSplitRankStatement.{u,r})
    (hpar : ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
      {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
      {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
      WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
      C.NormalizedBy w → C.Realizes t → t.Position v →
      ∀ (S : SplitChart R k), S.NormalizedBy w → ∀ (O : C.OriginModel S)
        (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)), C.Shift v h →
      ∀ z : GeometricLie.Points (AlgebraicClosure k) S.G, (fibre O h z).Nonempty →
      (∀ σ ∈ separableInertia F, ∀ x ∈ fibre O h z, σ • x ∈ fibre O h z) →
      Nonempty (TameParameters B (fibre O h z))) :
    GeometricResidualModelStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hn ht hv hd Γ hΓ M L hL
  obtain ⟨O⟩ := originModelExistence hp hr hn Γ.S Γ.norm
  obtain ⟨h, hh⟩ := shiftExistence (C := C) hp hr hd
  apply ResidualModel.compare h hred hrank O ht hv hΓ hh hL
  intro z hz
  have hs := stable_fibre h O hp hr ht hv hd hΓ hh hz
  obtain ⟨p⟩ := hpar hp hr hn ht hv Γ.S Γ.norm O h hh z (fibre_nonempty O h z) hs
  exact fixed_lift h O hp hr ht hv hd hΓ hh hs p

end Langlands.Endoscopy.Weighted.Facet
