import Langlands.AbelianScheme.AbelianInertiaSplitReduction
import Langlands.AbelianScheme.SplitTorsionModel
import Langlands.AbelianScheme.Tate.PrimeLevelMonodromyPGroup
import Langlands.AbelianScheme.Tate.FiniteTransport
import Langlands.AlgebraicGeometry.FiniteEtale.ArithmeticCyclotomicPower
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof
import Langlands.AlgebraicGeometry.FiniteEtale.PathPushforward
import Langlands.AlgebraicGeometry.FiniteEtale.TameConjugationStatement
import Langlands.AlgebraicGeometry.FiniteEtale.WeaklyUnramifiedDvrQuotientLift
import Langlands.CommutativeAlgebra.ArithmeticRegularLocalApproximationStatement

/-! # The arithmetic chart argument for split prime torsion -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology
open Langlands.CommutativeAlgebra
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.AbelianScheme

private def identityCoverLift {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) : Fiber s (cover (𝟙 S)) := Over.homMk s (by simp [cover])

private theorem identityCoverLift_eq_left {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ S) (x : Fiber s (cover (𝟙 S))) : x.left = s := by
  have hx := Over.w x
  change x.left ≫ 𝟙 _ = s at hx
  simpa using hx

private theorem sections_exhaust_fibre {S Z : Scheme.{u}}
    (f : Z ⟶ S) (Y : Cover S) {Ω Ω' : Type u} [Field Ω] [Field Ω']
    (s : Spec (.of Ω) ⟶ Z) (t : Spec (.of Ω') ⟶ Z)
    (hs : ∀ X : Cover Z, Finite (Fiber s X)) (ht : ∀ X : Cover Z, Finite (Fiber t X))
    (hsf : ∀ X : Cover S, Finite (Fiber (s ≫ f) X)) (htf : ∀ X : Cover S, Finite (Fiber (t ≫ f) X))
    (p : fiberFunctor s hs ≅ fiberFunctor t ht)
    (hx : ∀ x : Fiber (s ≫ f) Y, ∃ σ : Over.mk f ⟶ Y.obj, s ≫ σ.left = x.left)
    (x : Fiber (t ≫ f) Y) : ∃ σ : Over.mk f ⟶ Y.obj, t ≫ σ.left = x.left := by
  let pathEquiv : Fiber (s ≫ f) Y ≃ Fiber (t ≫ f) Y :=
    FintypeCat.equivEquivIso.symm ((pathPushforward f hsf htf p).app Y)
  obtain ⟨x₀, rfl⟩ := pathEquiv.surjective x
  obtain ⟨σ, hσ⟩ := hx x₀
  have hφ : σ.left ≫ Y.obj.hom = (cover (𝟙 Z)).obj.hom ≫ f :=
    (Over.w σ).trans (Category.id_comp f).symm
  have hh := pathPushforward_apply_left_of_comp f hsf htf p x₀ (identityCoverLift s) σ.left hφ hσ
  have hpoint : (p.hom.app (cover (𝟙 Z)) (identityCoverLift s)).left = t :=
    identityCoverLift_eq_left t _
  exact ⟨σ, (congrArg (· ≫ σ.left) hpoint).symm.trans hh.symm⟩

private theorem fibre_action_trivial_of_sections {S Z : Scheme.{u}} (f : Z ⟶ S) (Y : Cover S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Z)
    (hx : ∀ x : Fiber (s ≫ f) Y, ∃ σ : Over.mk f ⟶ Y.obj, s ≫ σ.left = x.left)
    (g : FundamentalGroup s (geometricFiberFinite s)) (x : Fiber (s ≫ f) Y) :
    fundamentalGroupMap f s (s ≫ f) rfl (geometricFiberFinite s) (geometricFiberFinite (s ≫ f)) g • x = x := by
  obtain ⟨σ, hσ⟩ := hx x
  apply Over.OverMorphism.ext
  have hφ : σ.left ≫ Y.obj.hom = (cover (𝟙 Z)).obj.hom ≫ f :=
    (Over.w σ).trans (Category.id_comp f).symm
  rw [fundamentalGroupMap_smul_left_of_comp f s (s ≫ f) rfl (geometricFiberFinite s)
    (geometricFiberFinite (s ≫ f)) g x (identityCoverLift s) σ.left hφ hσ,
    identityCoverLift_eq_left, hσ]

private theorem levelMonodromy_trivial_of_sections {S Z : Scheme.{u}} (a : Z ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Z)
    (A₀ : AbelianScheme S) (n : ℕ) (hn : 0 < n) (hu₀ : IsUnit (n : Γ(S, ⊤)))
    (hpts : ∀ y : Fiber (t ≫ a) (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀),
      ∃ v : Over.mk a ⟶ (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀).obj,
        t ≫ v.left = y.left)
    (g : FundamentalGroup t (geometricFiberFinite t))
    (x : Tate.Level ((baseChange a).obj A₀) (Over.mk t) n) :
    Tate.levelMonodromy t (geometricFiberFinite t) torsionFiniteEtale ((baseChange a).obj A₀)
      n hn (Tate.isUnit_natCast_pullback a n hu₀) g x = x := by
  let Y := Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀
  let hu := Tate.isUnit_natCast_pullback a n hu₀
  obtain ⟨e, he⟩ := Tate.exists_levelBaseChange_intertwiner a t (t ≫ a) rfl A₀ n hn hu₀ hu
  refine e.injective ((he g x).trans ?_)
  obtain ⟨y, hy⟩ := (Tate.kernelLevelEquiv A₀ (Over.mk (t ≫ a)) n).surjective (e x)
  rw [← hy, Tate.levelMonodromy_kernel]
  exact congrArg (fun z : Fiber (t ≫ a) Y ↦ Tate.kernelLevelEquiv A₀ (Over.mk (t ≫ a)) n (Additive.ofMul z))
    (fibre_action_trivial_of_sections a Y t hpts g y.toMul)

private theorem levelMonodromy_trivial_of_chartSections {S U Z : Scheme.{u}}
    [ConnectedSpace U] [IsLocallyNoetherian U] (b : U ⟶ S) (f : Z ⟶ U)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    (s : Spec (.of Ω) ⟶ U) (t : Spec (.of Ω') ⟶ Z)
    (A₀ : AbelianScheme S) (n : ℕ) (hn : 0 < n) (hu₀ : IsUnit (n : Γ(S, ⊤)))
    (hpts : ∀ y : Fiber (s ≫ b) (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀),
      ∃ v : Over.mk b ⟶ (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀).obj,
        s ≫ v.left = y.left)
    (g : FundamentalGroup t (geometricFiberFinite t))
    (x : Tate.Level ((baseChange (f ≫ b)).obj A₀) (Over.mk t) n) :
    Tate.levelMonodromy t (geometricFiberFinite t) torsionFiniteEtale ((baseChange (f ≫ b)).obj A₀)
      n hn (Tate.isUnit_natCast_pullback (f ≫ b) n hu₀) g x = x := by
  let Y := Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀
  let s' := t ≫ f
  let p := (geometricPathExists s s' (geometricFiberFinite s) (geometricFiberFinite s')).some
  refine levelMonodromy_trivial_of_sections (f ≫ b) t A₀ n hn hu₀ ?_ g x
  intro y
  let y' : Fiber (s' ≫ b) Y := Over.homMk y.left ((Over.w y).trans (Category.assoc t f b).symm)
  obtain ⟨v, hv⟩ := sections_exhaust_fibre b Y s s' (geometricFiberFinite s) (geometricFiberFinite s')
    (geometricFiberFinite (s ≫ b)) (geometricFiberFinite (s' ≫ b)) p hpts y'
  have hw : (f ≫ v.left) ≫ Y.obj.hom = f ≫ b := (Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) (Over.w v))
  exact ⟨Over.homMk (f ≫ v.left) hw, (Category.assoc _ _ _).symm.trans hv⟩

private theorem sections_of_ringPoints {C D L Ω : Type u}
    [CommRing C] [CommRing D] [CommRing L] [Field Ω] [Algebra C L] [Algebra D L]
    (φ : C →+* D) (hφ : (algebraMap D L).comp φ = algebraMap C L)
    (s : Spec (.of Ω) ⟶ Spec (.of L)) (Y : Cover (Spec (.of C)))
    (hpts : letI : Algebra C D := φ.toAlgebra
      ∀ x : Fiber (s ≫ Spec.algebraMap C L) Y, ∃ v : RingPoint C Y.obj D,
        s ≫ Spec.algebraMap D L ≫ v.left = x.left) :
    let b := Spec.map (CommRingCat.ofHom φ)
    let sD := s ≫ Spec.algebraMap D L
    ∀ x : Fiber (sD ≫ b) Y, ∃ v : Over.mk b ⟶ Y.obj, sD ≫ v.left = x.left := by
  intro b sD x
  have hcomp : Spec.algebraMap D L ≫ b = Spec.algebraMap C L := by
    change Spec.map (CommRingCat.ofHom (algebraMap D L)) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (algebraMap C L))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  have hs : sD ≫ b = s ≫ Spec.algebraMap C L := (Category.assoc _ _ _).trans
    (congrArg (s ≫ ·) hcomp)
  let x' : Fiber (s ≫ Spec.algebraMap C L) Y := Over.homMk x.left ((Over.w x).trans hs)
  obtain ⟨v, hv⟩ := hpts x'
  exact ⟨v, (Category.assoc _ _ _).trans hv⟩

private theorem model_prime_action_trivial
    {L Ω Ω' : Type u} [Field L] [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    (C D : Subalgebra ℤ L) (hCD : C ≤ D) (hD : D.FG)
    (s : Spec (.of Ω) ⟶ Spec (.of L)) (A₀ : AbelianScheme (Spec (.of ↥C)))
    (n : ℕ) (hn : 0 < n) (hu₀ : IsUnit (n : Γ(Spec (.of ↥C), ⊤)))
    (hpts : letI : Algebra ↥C ↥D := (Subalgebra.inclusion hCD).toRingHom.toAlgebra
      ∀ x : Fiber (s ≫ Spec.algebraMap ↥C L) (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀),
        ∃ v : RingPoint ↥C (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀).obj ↥D,
          s ≫ Spec.algebraMap ↥D L ≫ v.left = x.left)
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of ↥D)) (t : Spec (.of Ω') ⟶ Z) :
    let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCD).toRingHom)
    let a := f ≫ b
    let hu := Tate.isUnit_natCast_pullback a n hu₀
    ∀ (g : FundamentalGroup t (geometricFiberFinite t)) (x : Tate.Level ((baseChange a).obj A₀) (Over.mk t) n),
      Tate.levelMonodromy t (geometricFiberFinite t) torsionFiniteEtale ((baseChange a).obj A₀) n hn hu g x = x := by
  dsimp only
  intro g x
  let φ := (Subalgebra.inclusion hCD).toRingHom
  have hφ : (algebraMap ↥D L).comp φ = algebraMap ↥C L := rfl
  have : Algebra.FiniteType ℤ ↥D := (Subalgebra.fg_iff_finiteType _).mp hD
  have : IsNoetherianRing ↥D := Algebra.FiniteType.isNoetherianRing ℤ ↥D
  exact levelMonodromy_trivial_of_chartSections (Spec.map (CommRingCat.ofHom φ)) f
    (s ≫ Spec.algebraMap ↥D L) t A₀ n hn hu₀
    (sections_of_ringPoints φ hφ s (Tate.torsionCover torsionFiniteEtale A₀ n hn hu₀) hpts) g x

private theorem exists_levelPath_intertwiner {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [IsAlgClosed Ω] [IsAlgClosed Ω'] (s : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω') ⟶ S)
    (p : fiberFunctor s (geometricFiberFinite s) ≅ fiberFunctor t (geometricFiberFinite t))
    (A : AbelianScheme S) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤))) :
    ∃ e : Tate.Level A (Over.mk s) n ≃ₗ[ZMod n] Tate.Level A (Over.mk t) n,
      ∀ (g : FundamentalGroup s (geometricFiberFinite s)) (x : Tate.Level A (Over.mk s) n),
        e (Tate.levelMonodromy s (geometricFiberFinite s) torsionFiniteEtale A n hn hu g x) =
          Tate.levelMonodromy t (geometricFiberFinite t) torsionFiniteEtale A n hn hu
            (pathConjugation p g) (e x) := by
  let e : Tate.Level A (Over.mk s) n ≃ₗ[ZMod n] Tate.Level A (Over.mk t) n :=
    { Tate.levelTransport torsionFiniteEtale A n hn hu p with
      map_smul' := Tate.levelTransport_zmod_smul torsionFiniteEtale A n hn hu p }
  exact ⟨e, Tate.levelTransport_monodromy torsionFiniteEtale A n hn hu p⟩

private theorem levelMonodromyHom_eq_one_of_trivial {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (A : AbelianScheme S) {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    (hfix : ∀ (g : FundamentalGroup s (geometricFiberFinite s)) (x : Tate.Level A (Over.mk s) n),
      Tate.levelMonodromy s (geometricFiberFinite s) torsionFiniteEtale A n hn hu g x = x) :
    Tate.levelMonodromyHom s (geometricFiberFinite s) A hn hu = 1 :=
  MonoidHom.ext fun g => LinearEquiv.ext (hfix g)

private theorem levelMonodromyHom_eq_one_of_path {S : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    (s : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω') ⟶ S)
    (p : fiberFunctor s (geometricFiberFinite s) ≅ fiberFunctor t (geometricFiberFinite t))
    (A : AbelianScheme S) {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    (hfix : ∀ (g : FundamentalGroup s (geometricFiberFinite s)) (x : Tate.Level A (Over.mk s) n),
      Tate.levelMonodromy s (geometricFiberFinite s) torsionFiniteEtale A n hn hu g x = x) :
    Tate.levelMonodromyHom t (geometricFiberFinite t) A hn hu = 1 := by
  apply levelMonodromyHom_eq_one_of_trivial t A hn hu
  intro g z
  obtain ⟨g₀, rfl⟩ := (pathConjugation p).surjective g
  obtain ⟨w, hw⟩ := exists_levelPath_intertwiner s t p A n hn hu
  obtain ⟨y, rfl⟩ := w.surjective z
  rw [← hw, hfix]

private theorem pointedMap_of_square {S U V T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (f : T ⟶ U) (j : T ⟶ V) (b : U ⟶ S) (c : V ⟶ S) (hf : f ≫ b = j ≫ c)
    (t : Spec (.of Ω) ⟶ T) (s : Spec (.of Ω) ⟶ S) (hu : (t ≫ f) ≫ b = s) (hv : (t ≫ j) ≫ c = s)
    (g : FundamentalGroup t (geometricFiberFinite t)) :
    fundamentalGroupMap b (t ≫ f) s hu (geometricFiberFinite (t ≫ f)) (geometricFiberFinite s)
        (fundamentalGroupMap f t (t ≫ f) rfl (geometricFiberFinite t) (geometricFiberFinite (t ≫ f)) g) =
      fundamentalGroupMap c (t ≫ j) s hv (geometricFiberFinite (t ≫ j)) (geometricFiberFinite s)
        (fundamentalGroupMap j t (t ≫ j) rfl (geometricFiberFinite t) (geometricFiberFinite (t ≫ j)) g) := by
  have hcomp (a : T ⟶ S) (ha : t ≫ a = s) (a' : T ⟶ S) (ha' : t ≫ a' = s) (hh : a = a') :
      fundamentalGroupMap a t s ha (geometricFiberFinite t) (geometricFiberFinite s) =
        fundamentalGroupMap a' t s ha' (geometricFiberFinite t) (geometricFiberFinite s) := by
    subst a'
    rfl
  have h1 : t ≫ f ≫ b = s := (Category.assoc _ _ _).symm.trans hu
  have h2 : t ≫ j ≫ c = s := (Category.assoc _ _ _).symm.trans hv
  exact (DFunLike.congr_fun (fundamentalGroupMap_comp b (t ≫ f) s hu _ _ f t rfl h1 _) g).symm.trans
    ((DFunLike.congr_fun (hcomp _ h1 _ h2 hf) g).trans
      (DFunLike.congr_fun (fundamentalGroupMap_comp c (t ≫ j) s hv _ _ j t rfl h2 _) g))

private theorem exists_levelChart_intertwiner
    {S K U T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (i : T ⟶ K) (j : T ⟶ U) (b : K ⟶ S) (c : U ⟶ S) (hcomm : i ≫ b = j ≫ c)
    (t : Spec (.of Ω) ⟶ T) (A₀ : AbelianScheme S) (A : AbelianScheme K)
    (e : A ≅ (baseChange b).obj A₀) (n : ℕ) (hn : 0 < n)
    (hu₀ : IsUnit (n : Γ(S, ⊤))) (huK : IsUnit (n : Γ(K, ⊤))) (huU : IsUnit (n : Γ(U, ⊤))) :
    let sK := t ≫ i
    let sU := t ≫ j
    let iStar := fundamentalGroupMap i t sK rfl (geometricFiberFinite t) (geometricFiberFinite sK)
    let jStar := fundamentalGroupMap j t sU rfl (geometricFiberFinite t) (geometricFiberFinite sU)
    ∃ d : Tate.Level A (Over.mk sK) n ≃ₗ[ZMod n] Tate.Level ((baseChange c).obj A₀) (Over.mk sU) n,
      ∀ (g : FundamentalGroup t (geometricFiberFinite t)) (x : Tate.Level A (Over.mk sK) n),
        d (Tate.levelMonodromy sK (geometricFiberFinite sK) torsionFiniteEtale A n hn huK (iStar g) x) =
          Tate.levelMonodromy sU (geometricFiberFinite sU) torsionFiniteEtale
            ((baseChange c).obj A₀) n hn huU (jStar g) (d x) := by
  let sK := t ≫ i
  let sU := t ≫ j
  let s₀ := sU ≫ c
  have hK : sK ≫ b = s₀ := by
    change (t ≫ i) ≫ b = (t ≫ j) ≫ c
    rw [Category.assoc, Category.assoc, hcomm]
  obtain ⟨eK, heK⟩ := Tate.exists_levelBaseChange_intertwiner b sK s₀ hK A₀ n hn hu₀ huK
  obtain ⟨eU, heU⟩ := Tate.exists_levelBaseChange_intertwiner c sU s₀ rfl A₀ n hn hu₀ huU
  let eA := PolarizedFiniteLevel.levelIsoLinear e (Over.mk sK) n
  let iStar := fundamentalGroupMap i t sK rfl (geometricFiberFinite t) (geometricFiberFinite sK)
  let jStar := fundamentalGroupMap j t sU rfl (geometricFiberFinite t) (geometricFiberFinite sU)
  refine ⟨(eA.trans eK).trans eU.symm, fun g x ↦ eU.injective ?_⟩
  have h := Tate.levelMonodromy_map sK (geometricFiberFinite sK) torsionFiniteEtale A n hn huK
    e.hom (iStar g) x
  change Tate.levelMonodromy sK (geometricFiberFinite sK) torsionFiniteEtale ((baseChange b).obj A₀)
    n hn huK (iStar g) (eA x) = eA (Tate.levelMonodromy sK (geometricFiberFinite sK)
      torsionFiniteEtale A n hn huK (iStar g) x) at h
  simp only [LinearEquiv.trans_apply]
  rw [← h, heK, heU, pointedMap_of_square i j b c hcomm t s₀ hK rfl]
  let g₀ := fundamentalGroupMap c sU s₀ rfl (geometricFiberFinite sU) (geometricFiberFinite s₀) (jStar g)
  let T₀ := Tate.levelMonodromy s₀ (geometricFiberFinite s₀) torsionFiniteEtale A₀ n hn hu₀ g₀
  exact (eU.apply_symm_apply (T₀ (eK (eA x)))).trans
    (congrArg T₀ (eU.apply_symm_apply (eK (eA x))).symm)

private theorem levelEnd_conj_of_intertwines {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] (d : M ≃ₗ[R] N)
    (F : Module.End R M) (G : Module.End R N) (h : ∀ x, d (F x) = G (d x)) :
    d.conj F = G := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]

private theorem levelEnd_conj_of_equiv_conj {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (d F G : M ≃ₗ[R] M) (h : d * F * d⁻¹ = G) :
    d.conj F.toLinearMap = G.toLinearMap := by
  subst G
  rfl

private theorem lift_through_finite_image {G T : Type*} [Group G] [TopologicalSpace G]
    [Group T] {A : Type u} [Group A] (ℓ : ℕ) (f : T →* G) (ρ : G →* A)
    (hfin : Finite ρ.range) (hp : IsPGroup ℓ ρ.range)
    (hcont : let : TopologicalSpace A := ⊥; Continuous (ρ.rangeRestrict : G → ρ.range))
    (hlift : ∀ (H : Type u) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
      IsPGroup ℓ H → ∀ (θ : G →* H), Continuous θ →
        ∀ g, ∃ a : T, θ (f a) = θ g)
    (g : G) : ∃ a : T, ρ (f a) = ρ g := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  have := hfin
  obtain ⟨a, ha⟩ := hlift ρ.range hp ρ.rangeRestrict hcont g
  exact ⟨a, congrArg Subtype.val ha⟩

private theorem conjugate_through_finite_image {G T : Type*} [Group G] [TopologicalSpace G]
    [Group T] {A : Type u} [Group A] (ℓ q : ℕ) (j : T →* G) (ρ : G →* A)
    (hfin : Finite ρ.range) (hp : IsPGroup ℓ ρ.range)
    (hcont : let : TopologicalSpace A := ⊥; Continuous (ρ.rangeRestrict : G → ρ.range))
    (htame : ∀ (H : Type u) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
      IsPGroup ℓ H → ∀ (θ : G →* H), Continuous θ →
        ∀ a : T, ∃ σ : G, θ (σ * j a * σ⁻¹) = θ (j a) ^ q)
    (a : T) : ∃ σ : G, ρ σ * ρ (j a) * (ρ σ)⁻¹ = ρ (j (a ^ q)) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  have := hfin
  obtain ⟨σ, hσ⟩ := htame ρ.range hp ρ.rangeRestrict hcont a
  refine ⟨σ, ?_⟩
  have hσ' : ρ (σ * j a * σ⁻¹) = ρ (j a) ^ q := congrArg Subtype.val hσ
  simpa only [map_mul, map_inv, map_pow] using hσ'

private theorem map_pow_eq_of_image_eq {G T A : Type*} [Monoid G] [Monoid T] [Monoid A]
    (f : T →* G) (ρ : G →* A) (a : T) (g : G) (q : ℕ) (h : ρ (f a) = ρ g) :
    ρ (f (a ^ q)) = ρ (g ^ q) :=
  (congrArg ρ (map_pow f a q)).trans ((map_pow ρ (f a) q).trans
    ((congrArg (· ^ q) h).trans (map_pow ρ g q).symm))

private theorem exists_end_conj_of_chart {R M N P : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (w : M ≃ₗ[R] N) (v : N ≃ₗ[R] P) (d : P ≃ₗ[R] P)
    {f f' : Module.End R M} {g g' : Module.End R N} {k k' : Module.End R P}
    (hf : w.conj f = g) (hf' : w.conj f' = g') (hg : v.conj g = k) (hg' : v.conj g' = k')
    (hk : d.conj k = k') : ∃ e : M ≃ₗ[R] M, e.conj f = f' := by
  let eChart := w.trans v
  have hcompare : eChart.conj f = k := by
    rw [← LinearEquiv.conj_trans, LinearEquiv.trans_apply, hf, hg]
  have hcompare' : eChart.conj f' = k' := by
    rw [← LinearEquiv.conj_trans, LinearEquiv.trans_apply, hf', hg']
  refine ⟨eChart.trans (d.trans eChart.symm), ?_⟩
  rw [← LinearEquiv.conj_trans, LinearEquiv.trans_apply, hcompare, ← LinearEquiv.conj_trans,
    LinearEquiv.trans_apply, hk, ← hcompare', LinearEquiv.conj_symm_conj]

open Tate.PrimeAdic

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem exists_levelPowerConjugacy_of_chart
    {S K U Z : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    (f : Z ⟶ K) (j : Z ⟶ U) (b : K ⟶ S) (c : U ⟶ S) (hcomm : f ≫ b = j ≫ c)
    (s : Spec (.of Ω) ⟶ K) (t : Spec (.of Ω') ⟶ Z)
    (p : fiberFunctor s (geometricFiberFinite s) ≅
      fiberFunctor (t ≫ f) (geometricFiberFinite (t ≫ f)))
    (A₀ : AbelianScheme S) (A : AbelianScheme K) (e : A ≅ (baseChange b).obj A₀)
    (ℓ : ℕ) [hprime : Fact ℓ.Prime] (hu₁ : IsUnit (ℓ : Γ(K, ⊤))) (hx₁ : IsUnit (ℓ : Γ(U, ⊤)))
    (hu : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : Γ(K, ⊤)))
    (hu₀m : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : Γ(S, ⊤)))
    (huX : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : Γ(U, ⊤)))
    (htrivL : Tate.levelMonodromyHom (t ≫ f) (geometricFiberFinite (t ≫ f)) A hprime.out.pos hu₁ = 1)
    (htrivX : Tate.levelMonodromyHom (t ≫ j) (geometricFiberFinite (t ≫ j))
      ((baseChange c).obj A₀) hprime.out.pos hx₁ = 1)
    (q : ℕ)
    (lift : let sL := t ≫ f
      let fStar := fundamentalGroupMap f t sL rfl (geometricFiberFinite t) (geometricFiberFinite sL)
      ∀ (H : Type u) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
        IsPGroup ℓ H → ∀ (ρ : FundamentalGroup sL (geometricFiberFinite sL) →* H), Continuous ρ →
          ∀ g, ∃ a : FundamentalGroup t (geometricFiberFinite t), ρ (fStar a) = ρ g)
    (tame : let sX := t ≫ j
      let jStar := fundamentalGroupMap j t sX rfl (geometricFiberFinite t) (geometricFiberFinite sX)
      ∀ (H : Type u) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
        IsPGroup ℓ H → ∀ (ρ : FundamentalGroup sX (geometricFiberFinite sX) →* H), Continuous ρ →
          ∀ a : FundamentalGroup t (geometricFiberFinite t),
            ∃ σ, ρ (σ * jStar a * σ⁻¹) = ρ (jStar a) ^ q)
    (g : FundamentalGroup s (geometricFiberFinite s)) (n : ℕ) :
    ∃ d : Level A (Over.mk s) ℓ n ≃ₗ[ZMod (ℓ ^ n)] Level A (Over.mk s) ℓ n,
      d.conj (levelMonodromyZMod s (geometricFiberFinite s) A ℓ hu n g) =
        levelMonodromyZMod s (geometricFiberFinite s) A ℓ hu n (g ^ q) := by
  let hn₁ := hprime.out.pos
  let sL := t ≫ f
  let sX := t ≫ j
  let hFin := geometricFiberFinite s
  let hFinT := geometricFiberFinite t
  let hFinL := geometricFiberFinite sL
  let hFinX := geometricFiberFinite sX
  let fStar := fundamentalGroupMap f t sL rfl hFinT hFinL
  let jStar := fundamentalGroupMap j t sX rfl hFinT hFinX
  let A_X := (baseChange c).obj A₀
  let m := ℓ ^ n
  let hpos := pow_pos hn₁ n
  let ρL := Tate.levelMonodromyHom sL hFinL A hpos (hu n)
  let ρX := Tate.levelMonodromyHom sX hFinX A_X hpos (huX n)
  have hfinL := Tate.finite_levelMonodromyImage sL hFinL A hpos (hu n)
  have hfinX := Tate.finite_levelMonodromyImage sX hFinX A_X hpos (huX n)
  have hPL : IsPGroup ℓ ρL.range :=
    Tate.primeLevelMonodromyPGroup K Ω' sL hFinL A ℓ hu₁ htrivL n (hu n)
  have hPX : IsPGroup ℓ ρX.range :=
    Tate.primeLevelMonodromyPGroup U Ω' sX hFinX A_X ℓ hx₁ htrivX n (huX n)
  let gL := pathConjugation p g
  obtain ⟨a, hL⟩ := lift_through_finite_image ℓ fStar ρL hfinL hPL
    (Tate.continuous_levelMonodromyToImage sL hFinL A hpos (hu n)) lift gL
  have hLq := map_pow_eq_of_image_eq fStar ρL a gL q hL
  obtain ⟨σ, hX⟩ := conjugate_through_finite_image ℓ q jStar ρX hfinX hPX
    (Tate.continuous_levelMonodromyToImage sX hFinX A_X hpos (huX n)) tame a
  let d := ρX σ
  obtain ⟨w, hw⟩ := exists_levelPath_intertwiner s sL p A m hpos (hu n)
  obtain ⟨v, hv⟩ := exists_levelChart_intertwiner f j b c hcomm t A₀ A e m hpos
    (hu₀m n) (hu n) (huX n)
  let endS := levelMonodromyZMod s hFin A ℓ hu n
  let endL := levelMonodromyZMod sL hFinL A ℓ hu n
  let endX := levelMonodromyZMod sX hFinX A_X ℓ huX n
  have hP (z : FundamentalGroup s hFin) : w.conj (endS z) = endL (pathConjugation p z) :=
    levelEnd_conj_of_intertwines w _ _ (hw z)
  have hC (z : FundamentalGroup t hFinT) : v.conj (endL (fStar z)) = endX (jStar z) :=
    levelEnd_conj_of_intertwines v _ _ (hv z)
  have hLin : endL (fStar a) = endL gL := congrArg LinearEquiv.toLinearMap hL
  have hLinPow : endL (fStar (a ^ q)) = endL (gL ^ q) := congrArg LinearEquiv.toLinearMap hLq
  have hConj : d.conj (endX (jStar a)) = endX (jStar (a ^ q)) := levelEnd_conj_of_equiv_conj _ _ _ hX
  have hsource : w.conj (endS g) = endL (fStar a) := (hP g).trans hLin.symm
  have hsourcePow : w.conj (endS (g ^ q)) = endL (fStar (a ^ q)) :=
    (hP (g ^ q)).trans ((congrArg endL (map_pow (pathConjugation p) g q)).trans hLinPow.symm)
  exact exists_end_conj_of_chart w v d hsource hsourcePow (hC a) (hC (a ^ q)) hConj

/-- Arithmetic approximation, Kummer factorization and tame divisor conjugation imply finite
Tate power conjugacy when the action on the prime torsion is trivial. -/
def AbelianInertiaArithmeticReductionStatement : Prop :=
  ArithmeticRegularLocalApproximationStatement.{u, u, u} →
    StrictlyHenselianKummerFactorizationStatement.{u, u} →
    RegularDivisorTameConjugationStatement.{u, u} →
    SplitAbelianInertiaPowerConjugacyStatement.{u}

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Descend the abelian scheme and its split prime torsion to one arithmetic chart.
Use the finite prime-group images and the cyclotomic exponent of that chart at each level. -/
theorem abelianInertiaArithmeticReduction : AbelianInertiaArithmeticReductionStatement.{u} := by
  intro hApprox hKummer hTame W L _ _ _ _ _ _ _ _ A ℓ hprime hℓ Ω _ _ s hu hfix g
  let hn₁ := hprime.out.pos
  let hu₁ : IsUnit (ℓ : Γ(Spec (.of L), ⊤)) := by simpa using hu 1
  obtain ⟨C, D, hCD, _, hD, A₀, hu₀, ⟨e⟩, hpts⟩ := splitTorsionModel L Ω s A ℓ hn₁ hu₁ hfix
  have : Algebra.FiniteType ℤ ↥D := (Subalgebra.fg_iff_finiteType _).mp hD
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨W', _, _, _, _, _, i, _, hiπ, _, B, _, _, _, _, tB, jB, hlocB, htB, htB', hregB, hjB,
      ⟨kB, hkB, hki⟩, iFrac, jAway, fD, hiFrac, hjAway, hDmap⟩ :=
    hApprox W L π ↥D (algebraMap ↥D L) hπ
  let L' := FractionRing W'
  let : Algebra B W' := jB.toAlgebra
  have : IsLocalHom (algebraMap B W') := hlocB
  have hℓW' : IsUnit (ℓ : W') := by simpa using hℓ.map i
  have hℓB : IsUnit (ℓ : B) :=
    (isUnit_map_iff jB _).mp (by simpa only [map_natCast] using hℓW')
  have hjEq : jAway = traitGenericRingHom L' tB hjB.ne_zero := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tB)
    rw [hjAway]
    have hunit : IsUnit (((algebraMap W' L').comp (algebraMap B W')) tB) :=
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective W' L')).mpr hjB.ne_zero)
    exact (IsLocalization.Away.lift_comp tB hunit).symm
  let j := traitGenericMorphism L' tB hjB.ne_zero
  let f := Spec.map (CommRingCat.ofHom iFrac)
  let X := Spec (.of (Localization.Away tB))
  let b := Spec.algebraMap ↥C L
  let rD := Spec.map (CommRingCat.ofHom fD)
  let bD := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCD).toRingHom)
  let c := rD ≫ bD
  have hcomm : f ≫ b = j ≫ c := by
    have hcomp : (algebraMap ↥D L).comp (Subalgebra.inclusion hCD).toRingHom = algebraMap ↥C L := rfl
    change Spec.map (CommRingCat.ofHom iFrac) ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥C L)) =
      Spec.map (CommRingCat.ofHom (traitGenericRingHom L' tB hjB.ne_zero)) ≫
      Spec.map (CommRingCat.ofHom fD) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCD).toRingHom)
    rw [← hjEq, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← RingHom.comp_assoc, hDmap, RingHom.comp_assoc, hcomp]
  let Ω' := AlgebraicClosure L'
  let t := Spec.algebraMap L' Ω'
  let sL := t ≫ f
  let sX := t ≫ j
  let hFinL := geometricFiberFinite sL
  let hFin := geometricFiberFinite s
  let p := (geometricPathExists s sL hFin hFinL).some
  let A_X := (baseChange c).obj A₀
  let hu₀m (m : ℕ) : IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of ↥C), ⊤)) := by simpa using hu₀.pow m
  let huX (m : ℕ) : IsUnit ((ℓ ^ m : ℕ) : Γ(X, ⊤)) :=
    Tate.isUnit_natCast_pullback c (ℓ ^ m) (hu₀m m)
  let hx₁ := Tate.isUnit_natCast_pullback c ℓ hu₀
  have htrivL := levelMonodromyHom_eq_one_of_path s sL p A hn₁ hu₁ hfix
  have htrivX := levelMonodromyHom_eq_one_of_trivial sX A_X hn₁ hx₁
    (model_prime_action_trivial C D hCD hD s A₀ ℓ hn₁ hu₀ hpts rD sX)
  obtain ⟨q, hq⟩ := arithmeticCyclotomicPower (ResidueField B) kB hkB hki ℓ
  have hq' : CyclotomicPowerCondition (ResidueField B) ℓ q := hq
  refine Exists.intro q ?_
  constructor
  · exact hq.1
  intro n
  have lift := weaklyUnramifiedDvrQuotientLift hKummer W L W' L' i iFrac hiFrac π hπ hiπ ℓ hℓ t
  have tame := hTame B tB htB htB' hregB ℓ hℓB W' L' hjB Ω' t q hq'
  exact exists_levelPowerConjugacy_of_chart f j b c hcomm s t p A₀ A e ℓ hu₁ hx₁
    hu hu₀m huX htrivL htrivX q lift tame g n

/-- The three arithmetic inputs suffice for the exact quasi-unipotence proposition. -/
theorem abelianInertiaQuasiUnipotent_of_arithmetic
    (hApprox : ArithmeticRegularLocalApproximationStatement.{u, u, u})
    (hKummer : StrictlyHenselianKummerFactorizationStatement.{u, u})
    (hTame : RegularDivisorTameConjugationStatement.{u, u}) :
    AbelianInertiaQuasiUnipotentStatement.{u} :=
  abelianInertiaQuasiUnipotent_of_powerConjugacy
    (splitInertiaPowerConjugacyReduction (abelianInertiaArithmeticReduction hApprox hKummer hTame))

end Langlands.AbelianScheme
