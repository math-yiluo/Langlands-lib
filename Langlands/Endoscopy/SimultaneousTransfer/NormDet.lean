import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.Lie.CocharacterTangent
import Langlands.GroupScheme.Rational.RelativeWeylCharacterAction
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.Weil.Representation.Semisimplification
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # The determinant on the moving quotient of the pinned torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

universe u

section Linear

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

/-- If the displacement is fixed, each iterate adds the same displacement.
Periodicity then forces it to vanish. -/
private theorem displacement_eq_zero [CharZero K] (a : Module.End K V)
    (ha : IsOfFinOrder a) (x : V) (h : a (x - a x) = x - a x) : x - a x = 0 := by
  have step (m : ℕ) : (m : K) • (x - a x) = x - (a ^ m) x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, pow_succ', Module.End.mul_apply]
      have e := congrArg a ih
      rw [map_smul, h, map_sub] at e
      rw [e]
      abel
  obtain ⟨m, hm, he⟩ := ha.exists_pow_eq_one
  have hv := step m
  rw [he, Module.End.one_apply, sub_self] at hv
  exact (smul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

variable [FiniteDimensional K V]

private theorem movingDet_ne_zero [CharZero K] (a : Module.End K V)
    (ha : IsOfFinOrder a) : movingDet a ≠ 0 := by
  let b := LinearMap.id - a
  let W := LinearMap.ker b
  have hw : W ≤ W.comap b := by
    intro x hx
    change b x ∈ W
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  change (W.mapQ W b hw).det ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := W.mkQ_surjective y
  have h : W.mkQ (b x) = 0 := LinearMap.mem_ker.mp hy
  have h' : b (b x) = 0 := LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero W).mp h)
  change (x - a x) - a (x - a x) = 0 at h'
  exact (Submodule.Quotient.mk_eq_zero W).mpr
    (LinearMap.mem_ker.mpr (displacement_eq_zero a ha x (sub_eq_zero.mp h').symm))

/-- Removing the fixed subspace divides the characteristic polynomial of
`1 - a` by an explicit power of `X`. -/
private theorem movingDet_integer (a : Module.End K V)
    (h : ∃ p : Polynomial ℤ, (LinearMap.id - a).charpoly = p.map (Int.castRingHom K)) :
    ∃ z : ℤ, (z : K) = movingDet a := by
  obtain ⟨p, hp⟩ := h
  let b := LinearMap.id - a
  let W := LinearMap.ker b
  have hw : W ≤ W.comap b := by
    intro x hx
    change b x ∈ W
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  have hz : (b.restrict hw : W →ₗ[K] W) = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.mem_ker.mp v.property
  let r := Module.finrank K W
  refine ⟨(-1) ^ Module.finrank K (V ⧸ W) * p.coeff r, ?_⟩
  change _ = (W.mapQ W b hw).det
  have he := FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W b hw
  rw [hz, LinearMap.charpoly_zero] at he
  change b.charpoly = _ at hp
  have hc := congrArg (fun q : Polynomial K => q.coeff (0 + r)) (hp.symm.trans he)
  dsimp only [r] at hc
  rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_map, zero_add] at hc
  rw [LinearMap.det_eq_sign_charpoly_coeff, ← hc]
  simp [r]

private theorem charpoly_of_integral_matrix {I : Type u} [Fintype I] [DecidableEq I]
    (a : Module.End K V) (B : Module.Basis I K V) (M : Matrix I I ℤ)
    (hd : LinearMap.toMatrix B B a = M.map (Int.castRingHom K)) :
    ∃ p : Polynomial ℤ, (LinearMap.id - a).charpoly = p.map (Int.castRingHom K) := by
  refine ⟨(1 - M).charpoly, ?_⟩
  rw [← LinearMap.charpoly_toMatrix _ B, map_sub, LinearMap.toMatrix_id, hd,
    ← Matrix.charpoly_map, Matrix.map_sub _ (map_sub (Int.castRingHom K)),
    Matrix.map_one _ (map_zero (Int.castRingHom K)) (map_one (Int.castRingHom K))]

end Linear

set_option backward.isDefEq.respectTransparency false

section Order

variable {K : Type u} [Field K]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  {T : CommGroupScheme (Spec (CommRingCat.of K))}

/-- Iterating a translate of the twist introduces only an inner factor. -/
private theorem translate_power (α : G ≅ G) (e : rationalPoints G)
    (i : T.toGrp ⟶ G) (a : Aut T)
    (hs : i ≫ (adjointAt α e).hom = CommGroupScheme.groupHom a.asIso.hom ≫ i)
    (n : ℕ) : ∃ p : rationalPoints G,
    (i ≫ ((fun f : G ≅ G => f ≪≫ α)^[n] (Iso.refl G)).hom) ≫ (G.innerIso p).hom =
      CommGroupScheme.groupHom (a ^ n).asIso.hom ≫ i := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Function.iterate_zero_apply, Iso.refl_hom, innerIso_one_hom, Category.comp_id,
      Category.comp_id, pow_zero]
    exact (Category.id_comp i).symm
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨e * (p ≫ α.hom.hom.hom), ?_⟩
    rw [adjointAt, Iso.trans_hom] at hs
    rw [Function.iterate_succ_apply', Iso.trans_hom, innerIso_mul_hom,
      ← Category.assoc i, ← Category.assoc, Category.assoc _ α.hom,
      ← innerIso_hom_comp, ← Category.assoc, hp, Category.assoc, Category.assoc,
      hs, ← Category.assoc, pow_succ']
    rfl

/-- The finite image on the entire character lattice detects a power acting
trivially on the torus. -/
private theorem normalizing_order [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (i : T.toGrp ⟶ G) (hi : IsClosedSubgroup i) (hs : IsSplitTorus T.toGrp)
    (p : rationalPoints G) (a : Aut T) (h : IsNormalizingPoint i p a.asIso) :
    IsOfFinOrder a := by
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Finite (weylImage i) := splitTorusWeylImageFinite K G T hs i hi
  let w : normalizerPoints i := ⟨p, a.asIso, h⟩
  let v : weylImage i := ⟨weylAction i w, w, rfl⟩
  obtain ⟨m, hm, hv⟩ := (isOfFinOrder_of_finite v).exists_pow_eq_one
  have hw : weylAction i (w ^ m) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val hv
  have hn (j : ℕ) : IsNormalizingPoint i (w ^ j).val (a ^ j).asIso := by
    induction j with
    | zero => rw [pow_zero, pow_zero]; exact IsNormalizingPoint.one
    | succ j hj => rw [pow_succ', pow_succ']; exact h.mul hj
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Aut.ext ?_⟩
  apply (hs.characterAut_eq_one_iff _).mp
  rw [← hw]
  exact LinearEquiv.ext fun χ => (weylAction_eq i (n := w ^ m) (hn m) χ).symm

private theorem torus_order [IsAffineHom G.X.hom]
    (α : G ≅ G) (e : rationalPoints G) (P : SplitPinning G) (a : P.Iso P)
    (hs : a.groupIso = adjointAt α e) (n : ℕ) (hn : 0 < n) (t : rationalPoints G)
    (ht : (fun f : G ≅ G => f ≪≫ α)^[n] (Iso.refl G) = G.innerIso t) :
    IsOfFinOrder (Aut.of a.torusIso) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have sq := a.square
  rw [hs] at sq
  obtain ⟨p, hp⟩ := translate_power α e P.inclusion (Aut.of a.torusIso) sq n
  rw [ht, Category.assoc, ← innerIso_mul_hom] at hp
  have ha := normalizing_order P.inclusion P.isMaximalTorus.2.1 P.isSplitTorus
    (p * t) (Aut.of a.torusIso ^ n) hp
  obtain ⟨m, hm, h⟩ := ha.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos hn hm, (pow_mul _ _ _).trans h⟩

end Order

section Differential

variable {K : Type u} [Field K]
  {T : CommGroupScheme (Spec (CommRingCat.of K))} [IsAffineHom T.toGrp.X.hom]

private theorem differential_order (a : Aut T) (ha : IsOfFinOrder a) :
    IsOfFinOrder (Lie.targetMapLinear (CommGroupScheme.groupHom a.asIso.hom) K) := by
  let d := Lie.targetMapLinear (CommGroupScheme.groupHom a.asIso.hom) K
  have hd (m : ℕ) (x : Additive (lieKernel T.toGrp K)) :
      (d ^ m) x = Lie.targetMapLinear (CommGroupScheme.groupHom (a ^ m).asIso.hom) K x := by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_apply]
      apply Additive.toMul.injective
      apply Subtype.ext
      exact (Category.comp_id x.toMul.val).symm
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
      apply Additive.toMul.injective
      apply Subtype.ext
      exact Category.assoc x.toMul.val (CommGroupScheme.groupHom (a ^ m).asIso.hom).hom.hom
        (CommGroupScheme.groupHom a.asIso.hom).hom.hom
  obtain ⟨m, hm, he⟩ := ha.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, LinearMap.ext fun x => ?_⟩
  change (d ^ m) x = x
  rw [hd, he, ← pow_zero a, ← hd, pow_zero, Module.End.one_apply]

/-- The coordinates of the tangent to a cocharacter are integral. -/
private theorem tangent_coord (I : Type u) [Fintype I]
    (y : cocharacterLattice (splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I))
    (i : I) :
    (splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K).symm
        (Additive.ofMul (Lie.cocharacterTangent y)) i =
      (latticePairing _ (splitTorus.proj (Spec (CommRingCat.of K)) I i) y : K) := by
  let E := splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K
  have val (v : I → K) :
      (Lie.characterValue (splitTorus.proj (Spec (CommRingCat.of K)) I i)
        (E v).toMul.val : DualNumber K).snd = v i := by
    change (splitTorus.algebraPointsEquiv I (DualNumber K)
      (splitTorus.infinitesimalPoint (R := CommRingCat.of K) I K v).val i : DualNumber K).snd = _
    rw [splitTorus.infinitesimalPoint, MulEquiv.apply_symm_apply]
    rfl
  rw [← val (E.symm (Additive.ofMul (Lie.cocharacterTangent y))), LinearEquiv.apply_symm_apply]
  exact Lie.characterValue_cocharacterTangent_snd _ _

/-- In the Lie basis supplied by a splitting, the columns of the differential
are the lattice pairings of the images of the coordinate cocharacters. -/
private theorem differential_charpoly [LocallyOfFiniteType T.toGrp.X.hom]
    (hs : IsSplitTorus T.toGrp) (a : T ⟶ T) :
    ∃ p : Polynomial ℤ,
      (LinearMap.id - Lie.targetMapLinear (CommGroupScheme.groupHom a) K).charpoly =
        p.map (Int.castRingHom K) := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := hs
  let := Fintype.ofFinite I
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of K)) I).X.hom :=
    isAffineHom_splitTorus_spec _ I
  let c : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    CommGroupScheme.isoOfGroupIso e
  let E := splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K
  let B := (Pi.basisFun K I).map (E.trans (Lie.targetEquiv e K).symm)
  let d := Lie.targetMapLinear (CommGroupScheme.groupHom a) K
  let y := splitTorus.single (Spec (CommRingCat.of K)) I
  let M : Matrix I I ℤ := Matrix.of fun i j =>
    latticePairing _ (splitTorus.proj (Spec (CommRingCat.of K)) I i)
      (((y j ≫ c.inv) ≫ a) ≫ c.hom)
  have hd : LinearMap.toMatrix B B d = M.map (Int.castRingHom K) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply,
      LinearEquiv.trans_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change E.symm (Additive.ofMul (Lie.targetMap (CommGroupScheme.groupHom c.hom) K
      (Lie.targetMap (CommGroupScheme.groupHom a) K
        (Lie.targetMap (CommGroupScheme.groupHom c.inv) K
          (splitTorus.infinitesimalPoint (R := CommRingCat.of K) I K (Pi.single j 1)))))) i = _
    rw [← Lie.cocharacterTangent_single, Lie.cocharacterTangent_comp,
      Lie.cocharacterTangent_comp, Lie.cocharacterTangent_comp]
    exact tangent_coord I _ i
  exact charpoly_of_integral_matrix d B M hd

end Differential

set_option maxHeartbeats 800000 in
/-- Descent and nonvanishing of the pinned torus determinant. -/
theorem normDet : NormDetStatement.{u} := by
  intro F _ _ A B _ _ α θ h N
  obtain ⟨n, hn, t, ht⟩ := h
  have ha := torus_order ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso α) N.e
    N.P N.a N.pinned n hn t ht
  have hne : N.twistDet ≠ 0 := movingDet_ne_zero _ (differential_order (Aut.of N.a.torusIso) ha)
  obtain ⟨z, hz⟩ := movingDet_integer _ (differential_charpoly N.P.isSplitTorus N.a.torusIso.hom)
  have he : algebraMap F (AlgebraicClosure F) (z : F) = N.twistDet := by
    rw [map_intCast]
    exact hz
  refine ⟨z, ?_, he⟩
  intro hzero
  exact hne (he.symm.trans (by rw [hzero, map_zero]))

end Langlands.Endoscopy.SimultaneousTransfer
