import Langlands.Stabilization.Global.HeckeAuxiliaryProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeProperProof
import Langlands.Stabilization.Global.HeckeTwistProof
import Langlands.Stabilization.Global.HeckeComponentProof
import Langlands.Endoscopy.Global.AuxiliaryTwistTransport
import Langlands.Stabilization.Geometric.Descent.CentralizerProduct

/-! # Change of auxiliary groups on adelic tensors and component tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction
open Langlands.RestrictedTensor

namespace Langlands.Stabilization.Global
namespace HeckeAuxiliaryRead
universe w u
variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {d : S.Datum} {R : Realization d}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T T' : TransferSetup R ζ}
  {X Y : HeckeStage F}

def localize (e : X.G ≅ T.aux.group.G) (x : AdelicGroupPoints F X.G) (v : Place F) :
    (T.aux.localTarget v).points :=
  ((T.aux.H.localization v).component T.aux.index).atPlace
    (AdelicGroupPoints.map F _ _ e.hom x)

def value (T : TransferSetup R ζ) (y : ∀ v, (T.aux.localTarget v).points) :
    ∀ i, T.target.Local i → ℂ
  | none, g => (g (fun _ => ())).val (fun w => y (.inl w))
  | some p, g => (T.target (.inr p)).eval () (y (.inr p)) g

/-- Evaluation of the restricted tensors on component tests. At a fixed
point it suffices to specify products on sufficiently large stages. -/
structure Chart (E : TransferData T) (X : HeckeStage F) where
  iso : X.G ≅ T.aux.group.G
  read : E.stable.family.Test E.indices →ₗ[ℂ] X.D.space
  surjective : Function.Surjective read
  stable : ∀ g h, E.stable.family.Equivalent g h → X.stable (read g) = X.stable (read h)
  product : ∀ x, ∃ B : Finset (Block F), ∀ I : Index E.indices, B ⊆ I.val →
    ∀ g : ∀ i : I.val, E.stable.family.Local i,
      (read (RestrictedTensor.pure (K := ℂ) E.indices E.stable.family.unit I g)).val x =
        ∏ i : I.val, value T (localize (T := T) (X := X) iso x) i (g i)

variable {E : TransferData T} {E' : TransferData (T'.withSource T.sourceLevels)}
  {m : T'.aux.Map T.aux} (P : TransferSetup.WeightedPullback (T := T) (T' := T') m)
  (A : Chart E X) (B : Chart E' Y)

def projection (m : T'.aux.Map T.aux) : Y.G ⟶ X.G :=
  B.iso.hom ≫ m.map ≫ A.iso.inv

theorem coordinates (m : T'.aux.Map T.aux) (x : AdelicGroupPoints F Y.G) (v : Place F) :
    m.localPoints v (localize (T := T') (X := Y) B.iso x v) =
      localize (T := T) (X := X) A.iso (AdelicGroupPoints.map F _ _ (projection A B m) x) v := by
  unfold localize projection
  have eq := ((T'.aux.H.localization v).component T'.aux.index).mapHom_atPlace
    ((T.aux.H.localization v).component T.aux.index) m.map
    (AdelicGroupPoints.map F _ _ B.iso.hom x)
  rw [← Realization.QuasiSplitAuxiliary.Attached.Hom.adelic_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Realization.QuasiSplitAuxiliary.Attached.Hom.adelic_comp]
  exact eq

def scalar (y : ∀ v, (T'.aux.localTarget v).points) : Block F → ℂ
  | none => ∏ w, (P.χ (.inl w) (y (.inl w))).val
  | some p => (P.χ (.inr p) (y (.inr p))).val

theorem block (y : ∀ v, (T'.aux.localTarget v).points) (i : Block F) (g : T.target.Local i) :
    value (T'.withSource T.sourceLevels) y i (P.op i g) = scalar P y i * value T (fun v => m.localPoints v (y v)) i g := by
  cases i with
  | none => exact P.joint g (fun w => y (.inl w))
  | some p => exact P.finite p g (y (.inr p))

/-- The adelic weight factors at the actual local points, with one block
for all infinite places. -/
def Factors (χ : AdelicGroupPoints F Y.G →ₜ* ℂˣ) : Prop :=
  ∀ x, ∃ J : Finset (Block F), ∀ I : Finset (Block F), J ⊆ I →
    (∏ i : I, scalar P (localize (T := T') (X := Y) B.iso x) i) = (χ x).val

variable {P A B} {χ : AdelicGroupPoints F Y.G →ₜ* ℂˣ}
  {hs : Realization.Auxiliary.StronglyRegularStatement (F := F)}
  (c : E.AuxiliaryComparison (T' := T') E' hs P) (a : E.Hypotheses) (b : E'.Hypotheses)

theorem product_map {Idx : Type} {V W : Idx → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {M N : Finset Idx} {e : ∀ i, V i} {e' : ∀ i, W i}
    (op : ∀ i, V i →ₗ[ℂ] W i) (units : ∀ᶠ i in Filter.cofinite, op i (e i) = e' i)
    (r : Space ℂ V M e →ₗ[ℂ] ℂ) (l : Space ℂ W N e' →ₗ[ℂ] ℂ)
    (p : ∀ i, V i → ℂ) (q : ∀ i, W i → ℂ) (k : Idx → ℂ) (z : ℂ)
    (hr : ∃ I : Finset Idx, ∀ U : Index M, I ⊆ U.val → ∀ g,
      r (RestrictedTensor.pure M e U g) = ∏ i : U.val, p i (g i))
    (hl : ∃ J : Finset Idx, ∀ U : Index N, J ⊆ U.val → ∀ g,
      l (RestrictedTensor.pure N e' U g) = ∏ i : U.val, q i (g i))
    (hz : ∃ K : Finset Idx, ∀ U : Finset Idx, K ⊆ U → (∏ i : U, k i) = z)
    (h : ∀ i g, q i (op i g) = k i * p i g)
    (g : Space ℂ V M e) : l (RestrictedTensor.map M N e e' op units g) = z * r g := by
  suffices l.comp (RestrictedTensor.map M N e e' op units) = z • r from
    LinearMap.congr_fun this g
  obtain ⟨I, hI⟩ := hr
  obtain ⟨J, hJ⟩ := hl
  obtain ⟨K, hK⟩ := hz
  refine hom_ext_cofinal (I ∪ J ∪ K ∪ mapBound N units) ?_
  intro U hU t
  simp only [Finset.union_subset_iff] at hU
  obtain ⟨⟨⟨hi,hj⟩,hk⟩,hu⟩ := hU
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
    map_pure_of_subset _ _ _ _ _ _ U hu, hI U hi, hJ _ hj, ← hK U.val hk,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h i (t i)

/-- The component evaluation of the adelic map is the weighted pullback. -/
theorem evaluate (A : Chart E X) (B : Chart E' Y) (hχ : Factors P B χ)
    (g : T.target.Test E.exceptional) (x : AdelicGroupPoints F Y.G) :
    (B.read ((c.target a b).adelic E.indices E'.indices g)).val x =
      (χ x).val * (A.read g).val (AdelicGroupPoints.map F _ _ (projection A B m) x) := by
  let y := AdelicGroupPoints.map F _ _ (projection A B m) x
  let v := localize (T := T') (X := Y) B.iso x
  let u := localize (T := T) (X := X) A.iso y
  have he : (fun w => m.localPoints w (v w)) = u := funext (coordinates A B m x)
  have hb : ∀ i t, value (T'.withSource T.sourceLevels) v i (P.op i t) = scalar P v i * value T u i t :=
    fun i t => (block P v i t).trans (congrArg (fun j => scalar P v i * value T j i t) he)
  have hp := product_map (V := E.stable.family.Local) (W := E'.stable.family.Local)
    (M := E.indices) (N := E'.indices) (e := E.stable.family.unit) (e' := E'.stable.family.unit)
    (c.target a b).op (c.target a b).units
    (((LinearMap.proj y).comp X.D.space.subtype).comp A.read)
    (((LinearMap.proj x).comp Y.D.space.subtype).comp B.read)
    (value T u) (value (T'.withSource T.sourceLevels) v) (scalar P v) (χ x).val
    (A.product y) (B.product x) (hχ x) hb g
  exact hp

/-- The pointwise character is trivial on rational points and has unit modulus. -/
structure Weight (P : TransferSetup.WeightedPullback (T := T) (T' := T') m)
    (B : Chart E' Y) where
  character : AdelicGroupPoints F Y.G →ₜ* ℂˣ
  rational : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F Y.G, character x = 1
  unitary : ∀ x, ‖(character x : ℂ)‖ = 1
  product : Factors P B character

include c a b in
theorem maps (A : Chart E X) (B : Chart E' Y) (W : Weight P B) (f : X.D.space) :
    (fun x => (W.character x).val * f.val (AdelicGroupPoints.map F _ _ (projection A B m) x)) ∈
      Y.D.space := by
  obtain ⟨g,rfl⟩ := A.surjective f
  rw [← funext (evaluate c a b A B W.product g)]
  exact (B.read _).property

def twist (c : E.AuxiliaryComparison (T' := T') E' hs P) (a : E.Hypotheses)
    (b : E'.Hypotheses) (A : Chart E X) (B : Chart E' Y) (W : Weight P B) :
    HeckeTwist X Y where
  p := projection A B m
  χ := W.character
  rational := W.rational
  unitary := W.unitary
  maps := maps c a b A B W

theorem pull (A : Chart E X) (B : Chart E' Y) (W : Weight P B)
    (g : T.target.Test E.exceptional) :
    B.read ((c.target a b).adelic E.indices E'.indices g) = (twist c a b A B W).pull (A.read g) :=
  Subtype.ext (funext (evaluate c a b A B W.product g))

theorem changed (A : Chart E X) (B : Chart E' Y) (W : Weight P B)
    (g : T.target.Test E.exceptional) (x : AdelicGroupPoints F Y.G)
    (hx : W.character x ≠ 1)
    (hg : (A.read g).val (AdelicGroupPoints.map F _ _ (projection A B m) x) ≠ 0) :
    (B.read ((c.target a b).adelic E.indices E'.indices g)).val x ≠
      (A.read g).val (AdelicGroupPoints.map F _ _ (projection A B m) x) := by
  rw [evaluate c a b A B W.product]
  intro he
  exact hx (Units.ext (mul_right_cancel₀ hg (he.trans (one_mul _).symm)))

open HeckeDiagram
variable {Idx Idy : Type u} {U : Diagram.{w,u} F Idx} {V : Diagram.{w,u} F Idy}
  {D : HeckeDiagram U} {D' : HeckeDiagram V} {i : Idx} {j : Idy}

theorem residual (h : D.Inputs) (h' : D'.Inputs)
    (q : (V.site j).S.G.toMultipleGroup.IsQuasiSplit)
    (A : Chart E (D.X i)) (B : Chart E' (D'.X j)) (W : Weight P B)
    (t : ℝ) (ht : 0 ≤ t) (hc : Change D D' t i j (twist c a b A B W))
    {f : T.source.Test E.exceptional} {g : T.target.Test E.exceptional}
    {g' : T'.target.Test E'.exceptional}
    (hg : IsTransfer E f g)
    (hg' : IsTransfer E' (c.source.adelic E.indices E'.indices f) g') :
    D.residual i t (A.read g) = D'.residual j t (B.read g') := by
  have he := (E'.unique b (c.adelic a b hg) g').mp hg'
  have hv := h'.stable j q t ht _ _ (B.stable _ _ he)
  rw [hv, pull c a b A B W]
  exact (LinearMap.congr_fun
    (transport heckeLevels heckeProper heckeComponent heckeTwist D D' h h' ht hc).residual
    (A.read g)).symm

end HeckeAuxiliaryRead

open HeckeAuxiliaryRead
universe w u

/-- Changing auxiliary tests by normalized weighted pullback, with
independence for arbitrary transfers on the finer group. -/
def HeckeWeightedTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {S : Setting F} {d : S.Datum} {R : Realization d}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T T' : TransferSetup R ζ}
    {E : TransferData T} {E' : TransferData (T'.withSource T.sourceLevels)}
    {m : T'.aux.Map T.aux} {P : TransferSetup.WeightedPullback (T := T) (T' := T') m}
    {hs : Realization.Auxiliary.StronglyRegularStatement (F := F)}
    (c : E.AuxiliaryComparison (T' := T') E' hs P) (a : E.Hypotheses) (b : E'.Hypotheses)
    {Idx Idy : Type u} {U : Diagram.{w,u} F Idx} {V : Diagram.{w,u} F Idy}
    (D : HeckeDiagram U) (D' : HeckeDiagram V) (i : Idx) (j : Idy)
    (A : Chart E (D.X i)) (B : Chart E' (D'.X j)) (W : Weight P B),
    D.Inputs → D'.Inputs → (V.site j).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ (t : ℝ), 0 ≤ t → HeckeDiagram.Change D D' t i j (HeckeAuxiliaryRead.twist c a b A B W) →
    ∀ f : T.source.Test E.exceptional,
      (∃ g, IsTransfer E f g) ∧
      ∀ g, IsTransfer E f g →
        let u := c.source.adelic E.indices E'.indices f
        let v := (c.target a b).adelic E.indices E'.indices g
        IsTransfer E' u v ∧
        B.read v = (HeckeAuxiliaryRead.twist c a b A B W).pull (A.read g) ∧
        (∀ x, W.character x ≠ 1 →
          (A.read g).val (AdelicGroupPoints.map F _ _ (projection A B m) x) ≠ 0 →
          (B.read v).val x ≠ (A.read g).val (AdelicGroupPoints.map F _ _ (projection A B m) x)) ∧
        ∀ g', IsTransfer E' u g' → D.residual i t (A.read g) = D'.residual j t (B.read g')

end Langlands.Stabilization.Global
