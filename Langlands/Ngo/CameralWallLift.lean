import Langlands.Ngo.CameralWallBase
import Langlands.Ngo.CameralWallStabilizer
import Langlands.Ngo.CameralWallDivisibility

/-! # The inverse comparison along one root hyperplane -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open SplitCharacterPoint LocalSplitCell
open scoped CategoryTheory.MonObj
universe u
namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
    {B U : Type u} [CommRing B] [CommRing U] [Algebra k B] [Algebra k U]

local notation "P" => p.rootDatum
local notation "R" => toralInvariants k P
local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "D" => rootDiscriminant k P
local notation "J" => regularCentralizer b ε

private theorem compare (hj : IsComparison p b ε j) {x : S →ₐ[k] B} (f : B →ₐ[k] U)
    (hu : IsUnit (f (x (D).val))) {ξ : lieKernel p.torus.toGrp U} (hξ : IsToralTangent ξ (f.comp x))
    {g : Lie.AffinePoints G U}
    (hg : Lie.vectorPoints G U (G.adjoint U g (toralVector p ξ)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ((f.comp x).comp (R).val)).op ≫ ε)
    {a : fixedPoints k P (testAt P x)} {t : Lie.AffinePoints p.torus.toGrp B}
    (ht : ∀ m : characterLattice p.torus, (value m t : B) = evaluation P x (a.val (.ofAdd m))) :
    letI := (x.comp (R).val).toRingHom.toAlgebra
    letI := ((f.comp x).comp (R).val).toRingHom.toAlgebra
    let i : B →ₐ[R] U := {f.toRingHom with commutes' := fun _ => rfl}
    ∀ z : affinePoints J (testAt P (f.comp x)),
      j.app (testAt P (f.comp x)) z = (fixed k P).map (CommAlgCat.ofHom i) a →
      (z ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        Limits.pullback.fst G.X.hom (toralBase k P).hom =
        (g * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) * g⁻¹).left := by
  let := (x.comp (R).val).toRingHom.toAlgebra
  let := ((f.comp x).comp (R).val).toRingHom.toAlgebra
  intro i z hz
  obtain ⟨s, hs, hv⟩ := hj U (f.comp x) hu ξ hξ g hg z
  have he : s = Lie.affineMap p.torus.toGrp f t := by
    apply ext_of_isSplitTorus p.isSplitTorus
    intro m
    apply Units.ext
    rw [← hv m, hz, value_affineMap, ht]
    exact eval_map («P» := P) x f a (.ofAdd m)
  rw [he] at hs
  exact hs

private theorem extend_conjugate {r : p.rootIndex} {xp : Ga k ⟶ G}
    (hp : VectorGroup.IsTorusEquivariant p.inclusion xp (p.rootDatum.root r))
    {t : Lie.AffinePoints p.torus.toGrp B} {d q : B}
    (hq : (Lie.characterValue (p.rootDatum.root r) t : B) - 1 = d * q)
    (f : B →ₐ[k] U) {c : U} (hd : f d * c = -1) (g : Lie.AffinePoints G B) :
    ∃ w : Lie.AffinePoints G B, Lie.affineMap G f w =
      Lie.affineMap G f g * point xp c * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) *
        (Lie.affineMap G f g * point xp c)⁻¹ := by
  refine ⟨g * (point xp q * (t ≫ p.inclusion.hom.hom)) * g⁻¹, ?_⟩
  rw [map_mul, map_inv, map_mul, extend_conj p hp hq f hd, mul_inv_rev]
  simp only [mul_assoc]

private def extendsOver {V : Over (Spec (CommRingCat.of k))}
    (σ : V ⟶ Lie.vectorScheme G) (b : SchemeAction G (Lie.vectorScheme G))
    {A₀ U₀ : Over V.left} (i : U₀ ⟶ A₀) (z : U₀ ⟶ (regularCentralizer b σ).X)
    (w : U₀.left ⟶ G.X.left) : Prop :=
  (z ≫ (regularCentralizerInclusion b σ).hom.hom).left ≫
      Limits.pullback.fst G.X.hom V.hom = w →
    ∃ y : A₀ ⟶ (regularCentralizer b σ).X, i ≫ y = z

private theorem lift_on_tests {L T : Type u} [CommRing L] [Algebra k L] [CommRing T] [Algebra k T]
    (σ : Over.mk (algebraBaseMap k L) ⟶ Lie.vectorScheme G)
    (v : L →ₐ[k] T) (x : T →ₐ[k] B) (f : B →ₐ[k] U) (hf : Function.Injective f) :
    letI := (x.comp v).toRingHom.toAlgebra
    letI := ((f.comp x).comp v).toRingHom.toAlgebra
    let i : B →ₐ[L] U := {f.toRingHom with commutes' := fun _ => rfl}
    ∀ (z : affinePoints («R» := CommRingCat.of L) (regularCentralizer b σ)
        (CommAlgCat.of (CommRingCat.of L) U))
        (w : Lie.AffinePoints G B),
      extendsOver σ b ((algSpec (CommRingCat.of L)).map (CommAlgCat.ofHom i).op)
        z (Lie.affineMap G f w).left := by
  let := (x.comp v).toRingHom.toAlgebra
  let := ((f.comp x).comp v).toRingHom.toAlgebra
  have : IsScalarTower k L B := IsScalarTower.of_algebraMap_eq fun t => ((x.comp v).commutes t).symm
  have : IsScalarTower k L U :=
    IsScalarTower.of_algebraMap_eq fun t => (((f.comp x).comp v).commutes t).symm
  intro i z w he
  exact lift_stabilizer_left b σ i hf f (fun _ => rfl) (x := z) w he

private theorem lift_on_toral {ι₀ X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    (Q : RootDatum ι₀ X Y) (σ : toralBase k Q ⟶ Lie.vectorScheme G)
    (x : toralAlgebra k X →ₐ[k] B) (f : B →ₐ[k] U) (hf : Function.Injective f) :
    letI := (x.comp (toralInvariants k Q).val).toRingHom.toAlgebra
    letI := ((f.comp x).comp (toralInvariants k Q).val).toRingHom.toAlgebra
    let i : B →ₐ[toralInvariants k Q] U := {f.toRingHom with commutes' := fun _ => rfl}
    ∀ (z : affinePoints («R» := CommRingCat.of (toralInvariants k Q)) (regularCentralizer b σ)
          (testAt Q (f.comp x))) (w : Lie.AffinePoints G B),
      extendsOver σ b ((algSpec (CommRingCat.of (toralInvariants k Q))).map (CommAlgCat.ofHom i).op)
        z (Lie.affineMap G f w).left :=
  lift_on_tests (b := b) (L := toralInvariants k Q) (T := toralAlgebra k X) σ
    (toralInvariants k Q).val x f hf

/-- Over a ring where the regular translate of the toral vector is conjugate
into the section, the comparison recovers an integral group element. -/
theorem canLift_of_conjugator (hj : IsComparison p b ε j) (hc : GoodCharacteristic k p.base)
    {r : p.rootIndex} {xp : Ga k ⟶ G}
    (hp : VectorGroup.IsTorusEquivariant p.inclusion xp (p.rootDatum.root r))
    (x : S →ₐ[k] B) (f : B →ₐ[k] U) (hf : Function.Injective f) (hu : IsUnit (f (x (D).val)))
    {ξ : lieKernel p.torus.toGrp U} (hξ : IsToralTangent ξ (f.comp x))
    {c : U} (hd : f (x (toralLinear k (p.rootDatum.root r))) * c = -1)
    (g : Lie.AffinePoints G B)
    (hg : Lie.vectorPoints G U (G.adjoint U (Lie.affineMap G f g * point xp c) (toralVector p ξ)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ((f.comp x).comp (R).val)).op ≫ ε) :
    letI := (x.comp (R).val).toRingHom.toAlgebra
    letI := ((f.comp x).comp (R).val).toRingHom.toAlgebra
    CanLift j ({f.toRingHom with commutes' := fun _ => rfl} : B →ₐ[R] U) := by
  let := (x.comp (R).val).toRingHom.toAlgebra
  let := ((f.comp x).comp (R).val).toRingHom.toAlgebra
  intro a ha z hz
  obtain ⟨t, ht⟩ := exists_torus p x a
  obtain ⟨q, hq⟩ := exists_parameter p hc (x := x) (a := a) ha ht r
  obtain ⟨w, hw⟩ := extend_conjugate (p := p) (r := r) hp (t := t) hq f hd g
  have hl := lift_on_toral (b := b) P ε x f hf z w
  unfold extendsOver at hl
  refine hl ?_
  have he := compare hj (x := x) f hu (ξ := ξ) hξ (g := Lie.affineMap G f g * point xp c)
    hg (a := a) (t := t) ht z hz
  exact he.trans (congrArg (fun h : Lie.AffinePoints G U => h.left) hw.symm)

end Langlands.Ngo.Cameral.Wall
