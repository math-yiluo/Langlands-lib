import Langlands.Stabilization.Global.HeckeWeightedTransfer
import Langlands.Stabilization.Ordinary.Spectral.OrbitalTransfer

/-! # From auxiliary tensor evaluation to ordinary restricted transfer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry
open scoped Classical Pointwise CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary CentralFibre
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction
open Langlands.RestrictedTensor

namespace Langlands.Stabilization.Global.HeckeAuxiliaryRead
universe w u

section
variable {Idx : Type} {V : Idx → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {M : Finset Idx} {v : ∀ i, V i} (p : ∀ i, V i → ℂ)

/-- Product of the omitted reference factors, on all sufficiently large sets. -/
def Outside (v : ∀ i, V i) (I : Finset Idx) (z : ℂ) : Prop :=
  ∃ B : Finset Idx, ∀ J : Finset Idx, B ⊆ J →
    (∏ i ∈ J, if i ∈ I then (1 : ℂ) else p i (v i)) = z

theorem finite_product (l : Space ℂ V M v →ₗ[ℂ] ℂ)
    (hl : ∃ B : Finset Idx, ∀ J : Index M, B ⊆ J.val → ∀ g : ∀ i : J.val, V i,
      l (RestrictedTensor.pure M v J g) = ∏ i : J.val, p i (g i))
    (I : Index M) (g : ∀ i : I.val, V i) (z : ℂ) (hz : Outside p v I.val z) :
    l (RestrictedTensor.pure M v I g) = (∏ i : I.val, p i (g i)) * z := by
  obtain ⟨B, hB⟩ := hl
  obtain ⟨C, hC⟩ := hz
  let J : Index M := ⟨I.val ∪ (B ∪ C), I.property.trans Finset.subset_union_left⟩
  have hIJ : I ≤ J := Finset.subset_union_left
  let k (i : Idx) := if hi : i ∈ I.val then p i (g ⟨i, hi⟩) else 1
  let a (i : Idx) := if i ∈ I.val then (1 : ℂ) else p i (v i)
  have hk : (∏ i ∈ J.val, k i) = ∏ i : I.val, p i (g i) := by
    rw [← Finset.prod_subset (show I.val ⊆ J.val from hIJ)
      (show ∀ i ∈ J.val, i ∉ I.val → k i = 1 from fun _ _ h => dite_eq_right h),
      ← Finset.prod_attach]
    exact Finset.prod_congr rfl fun i _ => dite_eq_left i.property
  have ha : (∏ i ∈ J.val, a i) = z := hC _ (Finset.subset_union_right.trans Finset.subset_union_right)
  rw [← pure_extend M v hIJ, hB J (Finset.subset_union_left.trans Finset.subset_union_right),
    ← hk, ← ha, ← Finset.prod_mul_distrib, ← Finset.prod_attach J.val (fun i => k i * a i)]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases h : i.val ∈ I.val <;> simp [RestrictedTensor.extend, k, a, h]

end

variable {F : Type} [Field F] [NumberField F]
section
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {A : CentralDatum F G} (L : A.Level)

def outsideUnit (x : domain A.Z) : ℂ :=
  awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z)) (awayPart F G L.V x.val)

theorem inside (x : domain A.Z) (hx : outsideUnit L x ≠ 0) :
    atPlaces F G L.V x.val ∈ localDomain L.V A.Z := by
  let y := (productEquiv L.V A.Z).symm x
  exact fst_mem_heightSubgroup (fun _ h => awayHeight_eq_one_of_compact F G L.V L.K L.compact h)
    (awayCenter_mem L.V A.Z) (x := y.val) y.property (mem_mul_of_awayUnit_ne_zero hx)

end

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

variable {S : Setting F} {d : S.Datum} {R : Realization d}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T : TransferSetup R ζ}
  {E : TransferData T} {X : HeckeStage F} {Y : Site.{w} F}
  (B : Chart E X) (C : HeckeComponent Y X)

def componentPoint (j : Y.S.G.Index) (hj : j = C.index)
    (x : domain (Y.data.component j).A.Z) : AdelicGroupPoints F X.G := by
  subst j
  exact AdelicGroupPoints.map F _ _ C.iso.hom x.val

/-- Agreement of coordinates on the chosen blocks and of the normalized units
on their complement. The component belongs to the ordinary target site. -/
structure CompatibleAt (U : Coordinates.Target T.target Y.S.G) (L : Y.data.Level)
    (V : Finset (Place F)) : Prop where
  index : U.index = C.index
  outside : ∀ x : domain (Y.data.component U.index).A.Z,
    Outside (value T (localize (T := T) (X := X) B.iso (componentPoint C U.index index x)))
      T.target.unit (blocks V) (outsideUnit (L.test U.index) x)
  block : ∀ (x : domain (Y.data.component U.index).A.Z), outsideUnit (L.test U.index) x ≠ 0 →
    ∀ (i : blocks V) (g : T.target.Local i),
      value T (localize (T := T) (X := X) B.iso (componentPoint C U.index index x)) i g =
        U.block (ofPlaces F _ (L.test U.index).V (atPlaces F _ (L.test U.index).V x.val)) i g

theorem componentValue (j : Y.S.G.Index) (hj : j = C.index)
    (x : domain (Y.data.component j).A.Z) (g : X.D.space) :
    (C.extend g j).val x = g.val (componentPoint C j hj x) := by
  subst j
  rw [(heckeComponent C g).1]
  rfl

variable {U : Coordinates.Target T.target Y.S.G} {L : Y.data.Level}
  {V : Finset (Place F)} (hv : E.exceptional ⊆ V) (r : U.Fits L V)

def readAt : T.target.At V →ₗ[ℂ] X.D.space :=
  B.read.comp (E.stable.family.includeAt (E.stage hv))

theorem pure_value (h : CompatibleAt B C U L V)
    (g : ∀ i : blocks V, T.target.Local i) (x : domain (Y.data.component U.index).A.Z) :
    (C.extend (readAt B hv (PiTensorProduct.tprod ℂ g)) U.index).val x =
      (r.adelic (PiTensorProduct.tprod ℂ g) U.index).val x := by
  let y := componentPoint C U.index h.index x
  let p := value T (localize (T := T) (X := X) B.iso y)
  let l := ((LinearMap.proj y).comp X.D.space.subtype).comp B.read
  have he := finite_product (V := E.stable.family.Local) (M := E.indices)
    (v := E.stable.family.unit) p l (B.product y) (E.stage hv) g
    (outsideUnit (L.test U.index) x) (h.outside x)
  rw [componentValue C _ h.index]
  change l (RestrictedTensor.pure E.indices E.stable.family.unit (E.stage hv) g) =
    ((L.test U.index).adelic (r.atLevel (PiTensorProduct.tprod ℂ g) U.index)).val x
  rw [he, r.atLevel_index, CentralDatum.Level.adelic_apply, CentralFibre.extend_apply]
  change (∏ i : blocks V, p i (g i)) * outsideUnit (L.test U.index) x =
    extendByZero _ (U.restrict L V (PiTensorProduct.tprod ℂ g))
      (atPlaces F _ (L.test U.index).V x.val) * outsideUnit (L.test U.index) x
  by_cases hx : outsideUnit (L.test U.index) x = 0
  · rw [hx, mul_zero, mul_zero]
  rw [extendByZero_of_mem _ (inside _ _ hx), U.restrict_tprod]
  exact congrArg (· * outsideUnit (L.test U.index) x)
    (Finset.prod_congr rfl fun i _ => h.block x hx i (g i))

/-- Restriction of every included tensor agrees with the discrete test,
including zero on complementary components. -/
theorem projected (h : CompatibleAt B C U L V) :
    C.extend.comp (readAt B hv) = r.adelic := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro g
  funext j
  by_cases hj : j = U.index
  · subst j
    exact Subtype.ext (funext (pure_value B C hv r h g))
  · change C.extend (readAt B hv (PiTensorProduct.tprod ℂ g)) j =
      r.adelic (PiTensorProduct.tprod ℂ g) j
    rw [(heckeComponent C _).2.1 j (fun he => hj (he.trans h.index.symm)), r.adelic_other _ j hj]

section
variable {Y₁ Y₂ : Site.{w} F} {c : ProperClass Y₁.S} (P : Link Y₁ c Y₂)

abbrev Source := P.setup.source.Test P.transfer.exceptional
abbrev Target := P.setup.target.Test P.transfer.exceptional

/-- The restricted tensor on the source is represented at an ordinary level
giving the specified projected test. -/
def Represents (x : Y₁.Test) (f : Source P) : Prop :=
  ∃ (j : P.levels.I) (a : P.setup.source.At (P.levels.places j)),
    (P.levels.source j).adelic a = x ∧
    P.transfer.ordinary.family.includeAt (P.transfer.stage (P.levels.outside j)) a = f

theorem exists_pair (x : Y₁.Test) :
    ∃ (f : Source P) (g : Target P), Represents P x f ∧ IsTransfer P.transfer f g := by
  obtain ⟨m⟩ := P.nonempty_matching x
  exact ⟨_, _, ⟨m.level, m.f, m.source, rfl⟩, P.transfer.includeAt (P.levels.outside m.level) m.transfer⟩

def Compatible (B : Chart P.transfer X) (C : HeckeComponent Y₂ X) : Prop :=
  ∀ j, CompatibleAt B C (targetCoordinates P.setup P.levels.group)
    (P.levels.targetLevel j) (P.levels.places j)

theorem project_link (B : Chart P.transfer X) (C : HeckeComponent Y₂ X)
    (h : Compatible P B C) (j : P.levels.I) (g : P.setup.target.At (P.levels.places j)) :
    C.extend (B.read (P.transfer.stable.family.includeAt (P.transfer.stage (P.levels.outside j)) g)) =
      (P.levels.target j).adelic g :=
  LinearMap.congr_fun (projected B C (P.levels.outside j) (P.levels.target j) (h j)) g

end

variable {Idx : Type u} {A : Diagram.{w,u} F Idx} (D : HeckeDiagram A) (i : Idx)
  (t : ℝ) (c : ProperClass (A.site i).S)

/-- Conditions at the immediate descendants only. -/
structure Conditions : Prop where
  null : A.LowerNull i t
  normalized : ∀ a, (A.link i a).shift = 0
  stable : ∀ a, (D.X (A.next i a)).Stable (D.residual (A.next i a) t)

theorem conditions (h : D.Inputs) (ht : 0 ≤ t) : Conditions D i t :=
  ⟨h.null i t ht, h.normalized i, fun a =>
    h.stable (A.next i a) (A.link i a).target_quasi t ht⟩

theorem term (h : Conditions D i t)
    (B : Chart (A.link i c).transfer (D.X (A.next i c)))
    (hb : Compatible (A.link i c) B (D.C (A.next i c)))
    {x : (A.site i).Test} {f : Source (A.link i c)} {g : Target (A.link i c)}
    (hf : Represents (A.link i c) x f) (hg : IsTransfer (A.link i c).transfer f g) :
    A.transferred i c t x = D.residual (A.next i c) t (B.read g) := by
  obtain ⟨j, a, rfl, rfl⟩ := hf
  let P := A.link i c
  obtain ⟨b, hab⟩ := P.transfer.existsAt P.valid.transfer (P.levels.outside j) a
  have ht := A.transferred_match i t h.null c j hab
  rw [h.normalized c, NNReal.coe_zero, add_zero, ← project_link P B _ hb j b] at ht
  have he := (P.transfer.unique P.valid.transfer (P.transfer.includeAt (P.levels.outside j) hab) g).mp hg
  exact ht.trans (h.stable c _ _ (B.stable _ _ he)).symm

theorem sum (h : Conditions D i t)
    (b : ∀ a, Chart (A.link i a).transfer (D.X (A.next i a)))
    (hb : ∀ a, Compatible (A.link i a) (b a) (D.C (A.next i a)))
    (x : (A.site i).Test) (f : ∀ a, Source (A.link i a)) (g : ∀ a, Target (A.link i a))
    (hf : ∀ a, Represents (A.link i a) x (f a))
    (hg : ∀ a, IsTransfer (A.link i a).transfer (f a) (g a)) :
    HasSum (fun a : ProperClass (A.site i).S =>
      ((A.site i).S.iota a.val : ℂ) * D.residual (A.next i a) t ((b a).read (g a)))
      (A.proper i t x) :=
  (A.proper_hasSum i t x).congr_fun fun a =>
    congrArg (((A.site i).S.iota a.val : ℂ) * ·) (term D i t a h (b a) (hb a) (hf a) (hg a)).symm

/-- With the proper evaluations replaced by any adelic transfers, include
the principal value precisely in the quasisplit case. -/
theorem full_sum (h : Conditions D i t)
    (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
    (hi : ∀ a, IsSelf (A.site i).S a → (A.site i).S.iota a = 1)
    (ho : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → HeckeDiagram.Comparison A i t)
    (b : ∀ a, Chart (A.link i a).transfer (D.X (A.next i a)))
    (hb : ∀ a, Compatible (A.link i a) (b a) (D.C (A.next i a)))
    (x : (A.site i).Test) (f : ∀ a, Source (A.link i a)) (g : ∀ a, Target (A.link i a))
    (hf : ∀ a, Represents (A.link i a) x (f a))
    (hg : ∀ a, IsTransfer (A.link i a).transfer (f a) (g a)) :
    HasSum (fun a => ((A.site i).S.iota a : ℂ) *
      full (fun c => D.residual (A.next i c) t ((b c).read (g c))) (A.residual i t x) a)
      ((A.site i).ordinary t x) := by
  have he : A.endoscopic i t = (A.site i).ordinary t := by
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · exact A.endoscopic_quasi i hq t
    obtain ⟨W,hW⟩ := ho hq
    exact (A.endoscopic_eq_iff_above i t W).mpr hW
  have hs := A.endoscopic_hasSum i hp hi t x
  rw [he, Diagram.evaluation] at hs
  have hf' : (fun a => A.transferred i a t x) =
      fun a => D.residual (A.next i a) t ((b a).read (g a)) :=
    funext fun a => term D i t a h (b a) (hb a) (hf a) (hg a)
  rw [hf'] at hs
  exact hs

end Langlands.Stabilization.Global.HeckeAuxiliaryRead

namespace Langlands.Stabilization.Global
open HeckeAuxiliaryRead
universe w u

/-- Evaluation of the normalized links and the full weighted comparison
on projected tests, in particular on zero extensions of Hecke tests. -/
def HeckeLinkEvaluationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
    (D : HeckeDiagram A) (i : Idx) (t : ℝ), 0 ≤ t → Conditions D i t →
    ((A.site i).S.G.toMultipleGroup.IsQuasiSplit →
      (A.site i).S.IsEllipticRelevant (A.site i).S.principal) →
    (∀ a, IsSelf (A.site i).S a → (A.site i).S.iota a = 1) →
    (¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → HeckeDiagram.Comparison A i t) →
    ∀ (b : ∀ a, Chart (A.link i a).transfer (D.X (A.next i a))),
    (∀ a, Compatible (A.link i a) (b a) (D.C (A.next i a))) →
    ∀ x : (A.site i).Test,
    (∀ a, ∃ (f : Source (A.link i a)) (g : Target (A.link i a)),
      Represents (A.link i a) x f ∧ IsTransfer (A.link i a).transfer f g) ∧
    ∀ (f : ∀ a, Source (A.link i a)) (g : ∀ a, Target (A.link i a)),
    (∀ a, Represents (A.link i a) x (f a)) →
    (∀ a, IsTransfer (A.link i a).transfer (f a) (g a)) →
    (∀ a, A.transferred i a t x = D.residual (A.next i a) t ((b a).read (g a))) ∧
    HasSum (fun a : ProperClass (A.site i).S =>
      ((A.site i).S.iota a.val : ℂ) * D.residual (A.next i a) t ((b a).read (g a)))
      (A.proper i t x) ∧
    HasSum (fun a => ((A.site i).S.iota a : ℂ) *
      full (fun c => D.residual (A.next i c) t ((b c).read (g c))) (A.residual i t x) a)
      ((A.site i).ordinary t x)

end Langlands.Stabilization.Global
